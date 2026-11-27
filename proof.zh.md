# Onsager 李代数四族递归基在有限维不可约模上的对角化、公共特征基与过渡矩阵（完整中文证明）

本文档完整解决 Jae-Ho Lee（`arXiv:2611.28581v1`）第 11 节提出的全部三个公开问题（Problems 11.1, 11.2(i)–(iv), 11.3），并与形式化代码库 `OnsagerEigenbases`（[LoopAlgebra.lean](OnsagerEigenbases/LoopAlgebra.lean) 与 [TensorEigenbasis.lean](OnsagerEigenbases/TensorEigenbasis.lean)）及精确符号验证脚本 [verify.py](verify.py) 保持严格一一对应。

---

## 1. 问题背景与模分类

设 $`\mathbb{F}`$ 为特征 $`0`$ 的代数闭域，$`\mathcal{O}`$ 为由生成元 $`A, B`$ 及 Dolan–Grady 关系

$$
[A,[A,[A,B]]] = 4[A,B], \qquad [B,[B,[B,A]]] = 4[B,A]
$$

生成的 Onsager 李代数。由 Lee（`arXiv:2611.28581v1`, 引理 3.2 与定义 3.4 / 引理 3.5）定义 $`\mathcal{O}`$ 中的四族递归元素（$`k \in \mathbb{N} = \{0,1,2,\dots\}`$）：
- $`\psi_{k+1} = \frac{1}{2}(A_k + B_k) - \frac{1}{4}[A_k, B]`$，其中 $`A_0 = A, B_0 = B`$；
- $`A_{k+1} = \frac{1}{2}[\psi_{k+1}, A] - \psi_{k+1}`$，$`B_{k+1} = \frac{1}{2}[B, \psi_{k+1}] - \psi_{k+1}`$；
- $`\tilde\psi_{k+1} = A_k + B_k - \psi_{k+1}`$。

依据有限维不可约 $`\mathcal{O}`$-模的经典分类定理（Roan 1991, Date–Roan 2000, Hartwig 2007），任意有限维不可约 $`\mathcal{O}`$-模 $`V`$ 同构于扭曲的 $`\mathfrak{sl}_2`$-赋值模张量积：

$$
V \cong \mathbb{F}_{\alpha,\alpha^*} \otimes \bigotimes_{r=1}^{m} V_{d_r}(t_r),
$$

其中 $`\mathbb{F}_{\alpha,\alpha^*}`$（$`\alpha,\alpha^* \in \mathbb{F}`$）是由 $`A \mapsto \alpha`$、$`B \mapsto \alpha^*`$ 诱导的一维 $`\mathcal{O}`$-模；$`m \ge 0`$，$`d_r \in \mathbb{Z}_{\ge 1}`$；参数 $`t_1,\dots,t_m \in \mathbb{F}^\times \setminus \{\pm 1\}`$ 满足 $`z_r := \frac{t_r + t_r^{-1}}{2}`$ 互不相同；$`V_{d_r}(t_r) \cong \mathrm{Sym}^{d_r}(\mathbb{F}^2)`$ 是通过 Roan 嵌入 $`\xi : \mathcal{O} \hookrightarrow \mathfrak{sl}_2 \otimes \mathbb{F}[t, t^{-1}]`$ 在 $`t = t_r`$ 处赋值的 $`(d_r + 1)`$ 维不可约 $`\mathfrak{sl}_2(\mathbb{F})`$-模。

---

## 2. 主要结论（Problems 11.1–11.3 的完整解答）

**定理（Problems 11.1–11.3 完整解答）**：在任意有限维不可约 $`\mathcal{O}`$-模 $`V \cong \mathbb{F}_{\alpha,\alpha^*} \otimes \bigotimes_{r=1}^m V_{d_r}(t_r)`$ 上：

1. **普遍可对角化性与精确谱（Problem 11.1）**：四族 $`\{A_k, B_k, \psi_{k+1}, \tilde\psi_{k+1} : k \in \mathbb{N}\}`$ 中的**每一个元素**在 $`V`$ 上均**可对角化**。记一维特征标为

   $$
   \chi_{\alpha,\alpha^*}(A_0)=\alpha,\quad \chi_{\alpha,\alpha^*}(B_0)=\alpha^*,\quad \chi_{\alpha,\alpha^*}(A_k)=\chi_{\alpha,\alpha^*}(B_k)=\frac{(-1)^k}{2}(\alpha+\alpha^*)\ (k \ge 1),
   $$

   $$
   \chi_{\alpha,\alpha^*}(\psi_{k+1})=\chi_{\alpha,\alpha^*}(\tilde\psi_{k+1})=\frac{(-1)^k}{2}(\alpha+\alpha^*)\ (k \ge 0).
   $$

   则在 $`V`$ 上（按多重指标 $`\mathbf{j} = (j_1,\dots,j_m) \in \prod_{r=1}^m \{0,\dots,d_r\}`$ 计重数），各算子的特征值为：

   $$
   \lambda^{(A_k)}_{\mathbf{j}} = \chi_{\alpha,\alpha^*}(A_k) + \sum_{r=1}^m \frac{(-1)^k}{2^k}(1+z_r)^k (d_r - 2j_r),
   $$

   $$
   \lambda^{(B_k)}_{\mathbf{j}} = \chi_{\alpha,\alpha^*}(B_k) + \sum_{r=1}^m \frac{(-1)^k}{2^k}(1+z_r)^k (d_r - 2j_r),
   $$

   $$
   \lambda^{(\psi_{k+1})}_{\mathbf{j}} = \lambda^{(\tilde\psi_{k+1})}_{\mathbf{j}} = \chi_{\alpha,\alpha^*}(\psi_{k+1}) + \sum_{r=1}^m \frac{(-1)^k}{2^{k+1}}(1+z_r)^{k+1} (d_r - 2j_r).
   $$

2. **显式公共特征基（Problem 11.2(i)–(iv)）**：对 $`t \in \mathbb{F}^\times \setminus \{\pm 1\}`$ 定义四个可逆 $`2\times 2`$ 矩阵（**完全不依赖 $`k`$**）：

   $$
   P_A = \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix},\quad P_B(t) = \begin{pmatrix} t & t \\ 1 & -1 \end{pmatrix},\quad P_\psi(t) = \begin{pmatrix} t & -1 \\ 1 & 1 \end{pmatrix},\quad P_{\tilde\psi}(t) = \begin{pmatrix} 1 & -t \\ 1 & 1 \end{pmatrix}.
   $$

   设 $`\{e_0^{(d)}, \dots, e_d^{(d)}\}`$ 为 $`V_d = \mathrm{Sym}^d(\mathbb{F}^2)`$ 关于 $`H = \mathrm{diag}(1,-1)`$ 的标准权基（对应含 $`j`$ 个 $`1`$ 与 $`d-j`$ 个 $`0`$ 的全对称指示张量）。则对每个族 $`X \in \{A, B, \psi, \tilde\psi\}`$，向量组

   $$
   \mathbf{v}^{(X)}_{\mathbf{j}} := 1 \otimes \bigotimes_{r=1}^m \mathrm{Sym}^{d_r}\!\bigl(P_X(t_r)\bigr)\, e_{j_r}^{(d_r)} \qquad (0 \le j_r \le d_r,\ 1 \le r \le m)
   $$

   构成 $`V`$ 的一组基，且对整个族 $`\{X_k\}_{k \in \mathbb{N}}`$ 均为**公共特征基**。

3. **显式过渡矩阵（Problem 11.3）**：对任意 $`X, Y \in \{A, B, \psi, \tilde\psi\}`$，将 $`X`$-特征基用 $`Y`$-特征基线性表出的过渡矩阵为 Kronecker 积

   $$
   T_{X \to Y} = \bigotimes_{r=1}^m \mathrm{Sym}^{d_r}\!\bigl(P_Y(t_r)^{-1} P_X(t_r)\bigr),
   $$

   其中 $`2\times 2`$ 生成矩阵具有闭式表达，例如：

   $$
   P_A^{-1} P_B(t) = \frac{1}{2}\begin{pmatrix} t+1 & t-1 \\ t-1 & t+1 \end{pmatrix},\qquad P_A^{-1} P_\psi(t) = \frac{1}{2}\begin{pmatrix} t+1 & 0 \\ t-1 & -2 \end{pmatrix},
   $$

   $$
   P_A^{-1} P_{\tilde\psi}(t) = \frac{1}{2}\begin{pmatrix} 2 & 1-t \\ 0 & -(t+1) \end{pmatrix},\qquad P_\psi(t)^{-1} P_{\tilde\psi}(t) = \frac{1}{t+1}\begin{pmatrix} 2 & 1-t \\ t-1 & 2t \end{pmatrix}.
   $$

---

## 3. 分步严格证明

### 第一步：一维扭曲 $`\mathbb{F}_{\alpha,\alpha^*}`$ 的作用
任意一维 $`\mathcal{O}`$-模对应李代数同态 $`\chi_{\alpha,\alpha^*} : \mathcal{O} \to \mathbb{F}`$，必将导出李代数 $`[\mathcal{O}, \mathcal{O}]`$ 映为零。由此结合递归式立得：
- $`\chi_{\alpha,\alpha^*}(\psi_1) = \frac{1}{2}(\alpha+\alpha^*)`$；
- 对 $`k \ge 0`$ 归纳有 $`\chi_{\alpha,\alpha^*}(A_{k+1}) = \chi_{\alpha,\alpha^*}(B_{k+1}) = -\chi_{\alpha,\alpha^*}(\psi_{k+1})`$ 以及 $`\chi_{\alpha,\alpha^*}(\psi_{k+2}) = -\chi_{\alpha,\alpha^*}(\psi_{k+1})`$，故对一切 $`k \ge 0`$ 有 $`\chi_{\alpha,\alpha^*}(\psi_{k+1}) = \frac{(-1)^k}{2}(\alpha+\alpha^*)`$，对 $`k \ge 1`$ 有 $`\chi_{\alpha,\alpha^*}(A_k) = \chi_{\alpha,\alpha^*}(B_k) = \frac{(-1)^k}{2}(\alpha+\alpha^*)`$；
- 进一步 $`\chi_{\alpha,\alpha^*}(\tilde\psi_{k+1}) = \chi_{\alpha,\alpha^*}(A_k) + \chi_{\alpha,\alpha^*}(B_k) - \chi_{\alpha,\alpha^*}(\psi_{k+1}) = \frac{(-1)^k}{2}(\alpha+\alpha^*)`$。

在张量积 $`\mathbb{F}_{\alpha,\alpha^*} \otimes W`$ 上，$`\mathcal{O}`$ 按 $`\chi_{\alpha,\alpha^*}(X) I_W + \rho_W(X)`$ 作用；加上纯量单位矩阵的倍数不改变特征向量与可对角化性，仅将全部特征值平移 $`\chi_{\alpha,\alpha^*}(X)`$。

### 第二步：$`\mathfrak{sl}_2(\mathbb{F})`$ 上的闭式标量因子分解与一致共轭
在 $`t \in \mathbb{F}^\times \setminus \{\pm 1\}`$ 处，记 $`z = \frac{t+t^{-1}}{2}`$，则 $`1 + z = \frac{(t+1)^2}{2t} \neq 0`$。令

$$
M_A = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix},\quad M_B(t) = \begin{pmatrix} 0 & t \\ t^{-1} & 0 \end{pmatrix},\quad M_\psi(t) = \begin{pmatrix} \frac{t-1}{t+1} & \frac{2t}{t+1} \\ \frac{2}{t+1} & \frac{1-t}{t+1} \end{pmatrix},\quad M_{\tilde\psi}(t) = \begin{pmatrix} \frac{1-t}{t+1} & \frac{2t}{t+1} \\ \frac{2}{t+1} & \frac{t-1}{t+1} \end{pmatrix}.
$$

直接矩阵验算可得基础恒等式：

$$
\psi_1(t) = \frac{1+z}{2} M_\psi(t),\quad \frac{1}{2}[M_\psi(t), M_A] - M_\psi(t) = -M_A,\quad \frac{1}{2}[M_B(t), M_\psi(t)] - M_\psi(t) = -M_B(t),
$$

$$
M_A + M_B(t) - \frac{1+z}{2} M_\psi(t) = \frac{1+z}{2} M_{\tilde\psi}(t).
$$

对 $`k \in \mathbb{N}`$ 作数学归纳，立即得到全部 $`k \ge 0`$ 上的精确闭式分解：

$$
\mathrm{ev}_t(\xi(A_k)) = \frac{(-1)^k}{2^k}(1+z)^k M_A,\qquad \mathrm{ev}_t(\xi(B_k)) = \frac{(-1)^k}{2^k}(1+z)^k M_B(t),
$$

$$
\mathrm{ev}_t(\xi(\psi_{k+1})) = \frac{(-1)^k}{2^{k+1}}(1+z)^{k+1} M_\psi(t),\qquad \mathrm{ev}_t(\xi(\tilde\psi_{k+1})) = \frac{(-1)^k}{2^{k+1}}(1+z)^{k+1} M_{\tilde\psi}(t).
$$

关键之处在于每个递归族都共享**不依赖 $`k`$ 的矩阵方向** $`M_X(t)`$。计算行列式得

$$
\det P_A = -2 \neq 0,\quad \det P_B(t) = -2t \neq 0,\quad \det P_\psi(t) = t+1 \neq 0,\quad \det P_{\tilde\psi}(t) = 1+t \neq 0,
$$

且对四个族同时成立 $`M_X(t) P_X(t) = P_X(t) H`$，即 $`P_X(t)^{-1} M_X(t) P_X(t) = H = \mathrm{diag}(1,-1)`$。

### 第三步：提升至 $`\mathrm{Sym}^{d_r}(\mathbb{F}^2)`$ 与多因子张量积
在对称幂实现 $`\mathrm{Sym}^d(\mathbb{F}^2) \subseteq (\mathbb{F}^2)^{\otimes d}`$ 中，群作用 $`\mathrm{Sym}^d(P)`$ 与李代数微分作用 $`\rho_d(M)`$ 满足严格的 $`\mathrm{GL}_2`$-等变性：若 $`M P = P N`$，则 $`\rho_d(M) \circ \mathrm{Sym}^d(P) = \mathrm{Sym}^d(P) \circ \rho_d(N)`$，且 $`\rho_d(H)\, e_j^{(d)} = (d - 2j)\, e_j^{(d)}`$。
将上述等变性逐因子扩展至多因子张量空间 $`\bigotimes_{r=1}^m \mathrm{Sym}^{d_r}(\mathbb{F}^2)`$，结合李代数张量积作用的余乘法法则 $`\rho_W(X_k) = \sum_{r=1}^m I \otimes \cdots \otimes \rho_{d_r}(\mathrm{ev}_{t_r}(\xi(X_k))) \otimes \cdots \otimes I`$，立得 $`\mathbf{v}^{(X)}_{\mathbf{j}}`$ 对所有 $`k \in \mathbb{N}`$ 均为特征向量且特征值恰为 $`\lambda^{(X_k)}_{\mathbf{j}}`$。最后，由函子性 $`\mathrm{Sym}^{d_r}(P_Y(t_r))^{-1}\mathrm{Sym}^{d_r}(P_X(t_r)) = \mathrm{Sym}^{d_r}(P_Y(t_r)^{-1}P_X(t_r))`$ 及张量积乘法性，直接给出 Problem 11.3 的 Kronecker 积过渡矩阵公式。$`\blacksquare`$

---

## 4. 负对照（边界与非族元素）

1. **奇异参数 $`t = -1`$（NC1）**：在 $`t = -1`$ 处，$`M_A + M_B(-1) = 0`$ 且 $`\psi_1(-1) = 0`$，对应赋值模 $`V_1(-1)`$ 退化为可约模，必须从不可约分类的参数集 $`\mathbb{F}^\times \setminus \{\pm 1\}`$ 中排除。
2. **四族之外的不可对角化元素（NC2）**：在 $`i^2 = -1`$ 的域上且 $`t \neq 0, \pm 1`$ 时，李代数元素 $`X_{\mathrm{bad}} = A_0 + \frac{i}{t - t^{-1}}[A_0, B_0(t)] \in \mathcal{O}`$ 在 $`V_1(t)`$ 上满足 $`X_{\mathrm{bad}} \neq 0`$ 但 $`X_{\mathrm{bad}}^2 = 0`$，证明 $`\mathcal{O}`$ 中存在非零幂零元（从而不可对角化），反衬出 Lee 四族递归基普遍可对角化的结构独特性。
