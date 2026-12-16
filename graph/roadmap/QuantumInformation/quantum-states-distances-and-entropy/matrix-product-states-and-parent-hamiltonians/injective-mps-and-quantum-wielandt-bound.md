# Injective MPS and the quantum Wielandt inequality

A translation-invariant MPS with bond dimension $D \ge 1$ and $\kappa \le D^2$ linearly independent Kraus matrices $\{A^{[i]}\}$ is injective if the $L$-site map $\Gamma_L(X) = \sum_{i_1,\dots,i_L} \operatorname{Tr}(X A^{[i_1]} \cdots A^{[i_L]}) |i_1\cdots i_L\rangle$ is injective for some $L$; by the quantum Wielandt inequality, every primitive MPS is injective for every $L \ge (D^2 - \kappa + 1) D^2$.

Let $\{A^{[i]}\}_{i=1}^d \subset M_D(\mathbb{C})$ ($d \ge 2$, $D \ge 1$) define a translation-invariant MPS with transfer operator $\mathbb{E}(X) = \sum_{i=1}^d A^{[i]} X (A^{[i]})^\dagger$. Let $\kappa = \dim \operatorname{span}\{A^{[i]}\}_{i=1}^d \in \{1, \dots, \min(d, D^2)\}$ be the number of linearly independent site matrices. For each integer $L \ge 1$, define the $L$-site *MPS map* $\Gamma_L : M_D(\mathbb{C}) \to (\mathbb{C}^d)^{\otimes L}$ by

$$
\Gamma_L(X) = \sum_{i_1, \dots, i_L = 1}^{d} \operatorname{Tr}\!\bigl(X\, A^{[i_1]} \cdots A^{[i_L]}\bigr)\, |i_1 \cdots i_L\rangle.
$$

**(1) Injectivity and primitivity equivalence.** (Perez-Garcia–Verstraete–Wolf–Cirac 2007; Sanz–Perez-Garcia–Wolf–Cirac 2010, Section II) Call $\{A^{[i]}\}$ *injective* with *injectivity length $L_0$* if $\Gamma_{L_0}$ is injective (equivalently, $\operatorname{span}\{A^{[i_1]} \cdots A^{[i_{L_0}]}\} = M_D(\mathbb{C})$). When $\mathbb{E}$ is unital ($\mathbb{E}(I_D) = I_D$) with a full-rank fixed state $\Lambda > 0$, $\{A^{[i]}\}$ is injective for some finite $L_0 \ge 1$ if and only if $\mathbb{E}$ is *primitive* (i.e., $1$ is the unique peripheral eigenvalue of $\mathbb{E}$, simple with positive definite fixed points). Moreover, injectivity at $L_0$ implies injectivity at every $L \ge L_0$.

**(2) Quantum Wielandt inequality.** (Sanz–Perez-Garcia–Wolf–Cirac 2010, Theorem 2) Whenever $\mathbb{E}$ is primitive (so a finite injectivity length exists), the minimal injectivity length $L_0$ satisfies $L_0 \le (D^2 - \kappa + 1) D^2$; equivalently, $\Gamma_L$ is injective for every block length

$$
L \ge \bigl(D^2 - \kappa + 1\bigr)\, D^2
$$

(note $D^2 - \kappa + 1 \ge 1$ always because $\kappa \le D^2$, giving $L \ge 1$ when $D = 1$).

## Proof sketch

Under $\mathbb{E}(I_D) = I_D$, primitivity of the completely positive map $\mathbb{E}$ implies that for sufficiently large $L$, $\mathbb{E}^L(\rho) > 0$ for every density matrix $\rho \ge 0$, which by Kraus-operator spanning is equivalent to $\operatorname{span}\{A^{[i_1]} \cdots A^{[i_L]}\} = M_D(\mathbb{C})$ (injectivity of $\Gamma_L$). Since the nested subspaces $\mathcal{V}_k = \operatorname{span}\{A^{[i_1]} \cdots A^{[i_k]}\}$ (after shifting by a positive fixed point) have dimension strictly increasing at least once every $D^2$ steps—starting from $\dim \mathcal{V}_1 = \kappa$ and terminating at $\dim M_D(\mathbb{C}) = D^2$—Sanz et al. bound the hitting time to full matrix space by $(D^2 - \kappa + 1) D^2$, so $\Gamma_L$ is injective for all $L \ge (D^2 - \kappa + 1) D^2$.

## Depends on

- [MPS transfer operator and exponential decay of correlations](mps-transfer-operator-and-exponential-correlation-decay.md)

## Proof depends on

- [MPS transfer operator and exponential decay of correlations](mps-transfer-operator-and-exponential-correlation-decay.md)

## Sources

- M. Sanz, D. Perez-Garcia, M. M. Wolf and J. I. Cirac, *A quantum version of Wielandt's inequality*, IEEE Trans. Inform. Theory 56 (2010), 4668–4673, Section II and Theorem 2. <https://doi.org/10.1109/TIT.2010.2054552>
- D. Perez-Garcia, F. Verstraete, M. M. Wolf and J. I. Cirac, *Matrix product state representations*, Quantum Inf. Comput. 7 (2007), 401–430, Section 3. <https://doi.org/10.26421/QIC7.5-6-1>
