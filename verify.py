import json
import os
import sympy as sp

RECORD_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "records", "verification.json")


def sym_power_matrix(M, d):
    """
    Group representation matrix Sym^d(M) on Sym^d(F^2) with ordered basis
    e_j = u0^(d-j) u1^j (j = 0, ..., d).
    """
    u0, u1 = sp.symbols("u0 u1")
    mu0 = M[0, 0] * u0 + M[1, 0] * u1
    mu1 = M[0, 1] * u0 + M[1, 1] * u1
    cols = []
    for j in range(d + 1):
        expr = sp.expand((mu0 ** (d - j)) * (mu1 ** j))
        poly = sp.Poly(expr, u0, u1)
        col = [sp.simplify(poly.coeff_monomial(u0 ** (d - i) * u1 ** i)) for i in range(d + 1)]
        cols.append(col)
    return sp.Matrix(cols).T


def lie_sym_power(M, d):
    """
    Lie algebra representation rho_d(M) on Sym^d(F^2) (dim d+1)
    with basis e_j = u0^(d-j) u1^j (j = 0, ..., d).
    """
    u0, u1 = sp.symbols("u0 u1")
    du0 = M[0, 0] * u0 + M[1, 0] * u1
    du1 = M[0, 1] * u0 + M[1, 1] * u1
    cols = []
    for j in range(d + 1):
        term1 = (d - j) * (u0 ** (d - j - 1)) * du0 * (u1 ** j) if d - j > 0 else 0
        term2 = j * (u0 ** (d - j)) * (u1 ** (j - 1)) * du1 if j > 0 else 0
        expr = sp.expand(term1 + term2)
        poly = sp.Poly(expr, u0, u1)
        col = [sp.simplify(poly.coeff_monomial(u0 ** (d - i) * u1 ** i)) for i in range(d + 1)]
        cols.append(col)
    return sp.Matrix(cols).T


def bracket(X, Y):
    return X * Y - Y * X


def main():
    t = sp.Symbol("t", nonzero=True)
    z = (t + 1 / t) / 2

    # 1. Verify Roan embedding and recursive bases (Lemmas 3.2, 3.5, 4.1 of arXiv:2611.28581)
    A = sp.Matrix([[0, 1], [1, 0]])
    B = sp.Matrix([[0, t], [1 / t, 0]])

    dg1 = sp.simplify(bracket(A, bracket(A, bracket(A, B))) - 4 * bracket(A, B))
    dg2 = sp.simplify(bracket(B, bracket(B, bracket(B, A))) - 4 * bracket(B, A))
    assert dg1 == sp.zeros(2, 2) and dg2 == sp.zeros(2, 2), "Dolan-Grady failed"

    A_rec = [A]
    B_rec = [B]
    psi_rec = []
    for k in range(5):
        psi_kp1 = sp.simplify((A_rec[k] + B_rec[k]) / 2 - bracket(A_rec[k], B) / 4)
        psi_rec.append(psi_kp1)
        if k < 4:
            A_kp1 = sp.simplify(bracket(psi_kp1, A) / 2 - psi_kp1)
            B_kp1 = sp.simplify(bracket(B, psi_kp1) / 2 - psi_kp1)
            A_rec.append(A_kp1)
            B_rec.append(B_kp1)

    tpsi_rec = [sp.simplify(A_rec[k] + B_rec[k] - psi_rec[k]) for k in range(5)]

    M_psi_norm = sp.Matrix([[(t - 1) / (t + 1), 2 * t / (t + 1)], [2 / (t + 1), (1 - t) / (t + 1)]])
    M_tpsi_norm = sp.Matrix([[(1 - t) / (t + 1), 2 * t / (t + 1)], [2 / (t + 1), (t - 1) / (t + 1)]])
    for k in range(5):
        scale_AB = ((-1) ** k) * ((1 + z) ** k) / (2 ** k)
        scale_psi = ((-1) ** k) * ((1 + z) ** (k + 1)) / (2 ** (k + 1))
        assert sp.simplify(A_rec[k] - scale_AB * A) == sp.zeros(2, 2)
        assert sp.simplify(B_rec[k] - scale_AB * B) == sp.zeros(2, 2)
        assert sp.simplify(psi_rec[k] - scale_psi * M_psi_norm) == sp.zeros(2, 2)
        assert sp.simplify(tpsi_rec[k] - scale_psi * M_tpsi_norm) == sp.zeros(2, 2)

    # 2. Verify GL_2 conjugators P_X such that P_X^-1 M_X P_X = H = diag(1, -1)
    H = sp.Matrix([[1, 0], [0, -1]])
    P_map = {
        "A": sp.Matrix([[1, 1], [1, -1]]),
        "B": sp.Matrix([[t, t], [1, -1]]),
        "psi": sp.Matrix([[t, -1], [1, 1]]),
        "tpsi": sp.Matrix([[1, -t], [1, 1]]),
    }
    M_map = {"A": A, "B": B, "psi": M_psi_norm, "tpsi": M_tpsi_norm}
    for name in P_map:
        assert sp.simplify(P_map[name].inv() * M_map[name] * P_map[name] - H) == sp.zeros(2, 2)

    # Verify explicit closed-form 2x2 transition matrices
    expected_2x2_trans = {
        ("A", "B"): sp.Rational(1, 2) * sp.Matrix([[t + 1, t - 1], [t - 1, t + 1]]),
        ("A", "psi"): sp.Rational(1, 2) * sp.Matrix([[t + 1, 0], [t - 1, -2]]),
        ("A", "tpsi"): sp.Rational(1, 2) * sp.Matrix([[2, 1 - t], [0, -(t + 1)]]),
        ("psi", "tpsi"): sp.Matrix([[2 / (t + 1), (1 - t) / (t + 1)], [(t - 1) / (t + 1), 2 * t / (t + 1)]]),
    }
    for (y_name, x_name), mat in expected_2x2_trans.items():
        assert sp.simplify(P_map[y_name].inv() * P_map[x_name] - mat) == sp.zeros(2, 2)

    # 3. Verify on Sym^d(F^2) for d = 1, 2, 3, 4
    sym_d_verified = []
    for d in [1, 2, 3, 4]:
        rho_H = lie_sym_power(H, d)
        assert rho_H == sp.diag(*[d - 2 * j for j in range(d + 1)])
        for name in P_map:
            G_P = sym_power_matrix(P_map[name], d)
            rho_M = lie_sym_power(M_map[name], d)
            diag_check = sp.simplify(G_P.inv() * rho_M * G_P - rho_H)
            assert diag_check == sp.zeros(d + 1, d + 1), f"Failed for d={d}, {name}"
        sym_d_verified.append(d)

    # 4. Concrete test on non-thin twisted tensor product module:
    # V = F_{1/3, -1/5} \otimes V_1(2) \otimes V_2(3), dim = 6
    t1_val = sp.Rational(2)
    t2_val = sp.Rational(3)
    alpha_val = sp.Rational(1, 3)
    alpha_star_val = sp.Rational(-1, 5)
    z1_val = (t1_val + 1 / t1_val) / 2
    z2_val = (t2_val + 1 / t2_val) / 2

    def eval_X_on_V(family, k_val):
        if k_val == 0 and family == "A":
            chi = alpha_val
        elif k_val == 0 and family == "B":
            chi = alpha_star_val
        else:
            chi = sp.Rational((-1) ** k_val, 2) * (alpha_val + alpha_star_val)

        if family in ("A", "B"):
            sc1 = sp.Rational((-1) ** k_val, 2 ** k_val) * ((1 + z1_val) ** k_val)
            sc2 = sp.Rational((-1) ** k_val, 2 ** k_val) * ((1 + z2_val) ** k_val)
        else:
            sc1 = sp.Rational((-1) ** k_val, 2 ** (k_val + 1)) * ((1 + z1_val) ** (k_val + 1))
            sc2 = sp.Rational((-1) ** k_val, 2 ** (k_val + 1)) * ((1 + z2_val) ** (k_val + 1))

        R1 = sc1 * lie_sym_power(M_map[family].subs(t, t1_val), 1)
        R2 = sc2 * lie_sym_power(M_map[family].subs(t, t2_val), 2)
        op = sp.kronecker_product(R1, sp.eye(3)) + sp.kronecker_product(sp.eye(2), R2) + chi * sp.eye(6)
        return sp.simplify(op), chi, sc1, sc2

    tensor_checks = {}
    basis_matrices = {}
    for family in ["A", "B", "psi", "tpsi"]:
        G1 = sym_power_matrix(P_map[family].subs(t, t1_val), 1)
        G2 = sym_power_matrix(P_map[family].subs(t, t2_val), 2)
        G_tot = sp.kronecker_product(G1, G2)
        basis_matrices[family] = G_tot
        eig_checks = {}
        for k_val in [0, 1, 2, 3]:
            op, chi, sc1, sc2 = eval_X_on_V(family, k_val)
            D_actual = sp.simplify(G_tot.inv() * op * G_tot)
            off_diag = D_actual - sp.diag(*[D_actual[i, i] for i in range(6)])
            assert off_diag == sp.zeros(6, 6), f"Not diagonal for {family}, k={k_val}"
            expected_eigs = [
                chi + sc1 * (1 - 2 * j1) + sc2 * (2 - 2 * j2)
                for j1 in range(2) for j2 in range(3)
            ]
            assert [D_actual[i, i] for i in range(6)] == expected_eigs
            eig_checks[f"k={k_val}"] = [str(e) for e in expected_eigs]
        tensor_checks[family] = eig_checks

    transition_checks = {}
    for f1 in ["A", "B", "psi", "tpsi"]:
        for f2 in ["A", "B", "psi", "tpsi"]:
            T_direct = sp.simplify(basis_matrices[f2].inv() * basis_matrices[f1])
            T_1 = sym_power_matrix(P_map[f2].subs(t, t1_val).inv() * P_map[f1].subs(t, t1_val), 1)
            T_2 = sym_power_matrix(P_map[f2].subs(t, t2_val).inv() * P_map[f1].subs(t, t2_val), 2)
            T_kron = sp.simplify(sp.kronecker_product(T_1, T_2))
            assert T_direct == T_kron
            transition_checks[f"{f1}->{f2}"] = True

    # 5. Negative Controls
    A_m1 = A.subs(t, -1)
    B_m1 = B.subs(t, -1)
    assert A_m1 + B_m1 == sp.zeros(2, 2)
    assert z.subs(t, -1) == -1
    psi_1_m1 = sp.simplify((A_m1 + B_m1) / 2 - bracket(A_m1, B_m1) / 4)
    assert psi_1_m1 == sp.zeros(2, 2)

    t_nc = sp.Rational(2)
    A_nc = A.subs(t, t_nc)
    B_nc = B.subs(t, t_nc)
    lam_nc = sp.I / (t_nc - 1 / t_nc)
    X_bad = sp.simplify(A_nc + lam_nc * bracket(A_nc, B_nc))
    assert X_bad != sp.zeros(2, 2)
    assert sp.simplify(X_bad ** 2) == sp.zeros(2, 2)

    os.makedirs(os.path.dirname(RECORD_PATH), exist_ok=True)
    record = {
        "problem": "prob_07",
        "arxiv_id": "2611.28581v1",
        "title": "Some attractive bases for the Onsager Lie algebra",
        "author": "Jae-Ho Lee",
        "verified": {
            "dolan_grady_relations": True,
            "recursive_vs_closed_form_k0_to_k4": True,
            "sl2_conjugators_verified": ["A", "B", "psi", "tpsi"],
            "explicit_2x2_transitions_verified": 4,
            "symmetric_power_diagonalization_d": sym_d_verified,
            "non_thin_twisted_tensor_module": {
                "parameters": {"t1": "2", "t2": "3", "d1": 1, "d2": 2, "alpha": "1/3", "alpha_star": "-1/5"},
                "all_families_diagonalizable_k0_to_k3": True,
                "spectrum_examples": tensor_checks,
                "kronecker_transition_matrices_verified": len(transition_checks),
            },
        },
        "negative_controls": {
            "NC1_singular_t_minus_1_reducible_collapse": True,
            "NC2_non_family_element_in_O_nilpotent_non_diagonalizable": True,
        },
    }
    with open(RECORD_PATH, "w", encoding="utf-8") as f:
        json.dump(record, f, indent=2)
    print("verify.py PASSED")


if __name__ == "__main__":
    main()
