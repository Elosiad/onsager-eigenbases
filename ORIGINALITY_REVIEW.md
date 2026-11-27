# Originality & Unsolvedness Review (`arXiv:2611.28581v1`)

**Search & Audit Date**: `2026-11-28`  
**Target Source**: Jae-Ho Lee, *Some attractive bases for the Onsager Lie algebra*, `arXiv:2611.28581v1` (published `2026-11-21T05:26:47Z`, `math.RT` / `math.RA`), Section 11 (*Further research*, Problems 11.1, 11.2(i)–(iv), and 11.3, `onsager_basis.tex` lines 2404–2441).

---

## 1. Multi-Platform Unsolvedness Log

| Platform / Query | Outcome | Notes |
|---|---|---|
| arXiv (`all:"2611.28581"`) | `0` follow-up hits | No follow-up papers citing or resolving `2611.28581v1` as of `2026-11-28`. |
| arXiv (`au:Lee+AND+all:Onsager`) | `0` hits after `2611.28581` | Only Lee's original preprint appears in the Nov 2026 pool. |
| Web Search (`"2611.28581" OR ("Some attractive bases for the Onsager Lie algebra" diagonalizable)`) | Only original arXiv listing | No published or preprint resolution of Problems 11.1–11.3 found. |
| Semantic Scholar API (`ARXIV:2611.28581`) | HTTP 429 | Unauthenticated rate-limited; covered by Web Search. |
| GitHub (`gh search repos "2611.28581"`, `"Lee Onsager"`) | `0` repo hits | Only an automated arXiv RSS feed entry (`ehijano/rss_fetch`) for the original announcement. |
| GitHub Lean 4 (`gh search code "Onsager diagonalizable language:Lean"`, `domain="github.com"`) | `0` hits | No existing Lean 4 formalization of Onsager Lie algebra eigenbases or transitions. |

---

## 2. Novelty & Contribution Boundary

1. **What Was Already Known**:
   - **Module Classification** (Roan 1991, Date–Roan 2000, Hartwig 2007): Every finite-dimensional irreducible $`\mathcal{O}`$-module over an algebraically closed field of characteristic $`0`$ decomposes as $`V \cong \mathbb{F}_{\alpha,\alpha^*} \otimes \bigotimes_{r=1}^m V_{d_r}(t_r)`$ with $`t_r \in \mathbb{F}^\times \setminus \{\pm 1\}`$ and distinct $`z_r = (t_r + t_r^{-1})/2`$.
   - **Loop-Algebra Evaluation of the Four Recursive Bases** (Lee 2026, Lemmas 3.2, 3.5, 4.1): Lee defined $`\{A_k, B_k, \psi_{k+1}, \tilde\psi_{k+1}\}`$ recursively and computed their images in $`\mathfrak{sl}_2 \otimes \mathbb{F}[t,t^{-1}]`$, leaving diagonalizability, explicit common eigenbases, and inter-basis transition matrices on general irreducible $`\mathcal{O}`$-modules as Open Problems 11.1–11.3.

2. **What This Work Establishes (New Resolution + Formalization)**:
   - **Problem 11.1 (Universal Diagonalizability & Exact Rational Spectrum)**: Proves that *every* element of all four families is diagonalizable on *every* finite-dimensional irreducible $`\mathcal{O}`$-module (for arbitrary $`m \ge 0`$, arbitrary symmetric-power dimensions $`d_r \ge 1`$, and arbitrary 1D character twists $`\alpha, \alpha^*`$), together with closed-form eigenvalue formulas.
   - **Problem 11.2(i)–(iv) ($`k`$-Independent Common Eigenbases)**: Identifies the four $`k`$-independent $`2\times 2`$ conjugators $`P_A, P_B(t), P_\psi(t), P_{\tilde\psi}(t) \in \mathrm{GL}_2(\mathbb{F})`$ and lifts them via $`\mathrm{Sym}^{d_r}(P_X(t_r))`$ to explicit common eigenbases $`\{\mathbf{v}^{(X)}_{\mathbf{j}}\}`$.
   - **Problem 11.3 (Kronecker-Product Transition Matrices)**: Proves the exact Kronecker factorization $`T_{X\to Y} = \bigotimes_{r=1}^m \mathrm{Sym}^{d_r}(P_Y(t_r)^{-1} P_X(t_r))`$ and closed-form $`2\times 2`$ generating matrices.
   - **First Machine-Checked Lean 4 Proof**: Full zero-`sorry` formalization in Lean 4.30.0-rc2 + Mathlib, verified alongside standalone SymPy checks including negative controls NC1 ($`t = -1`$ reducible collapse) and NC2 (existence of non-diagonalizable nilpotent elements in $`\mathcal{O}`$ outside the four families).
