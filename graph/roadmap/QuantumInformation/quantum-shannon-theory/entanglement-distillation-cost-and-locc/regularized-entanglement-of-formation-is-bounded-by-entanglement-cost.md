# Regularized entanglement of formation is bounded by entanglement cost

Let $\mathcal H_A,\mathcal H_B$ be finite-dimensional complex [Hilbert spaces](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md) of positive dimensions, and let $\rho$ be a [density operator](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md) on $\mathcal H_A\otimes\mathcal H_B$.

Let $E_F$ be the entanglement of formation, $E_F^\infty$ its regularization, $E_C$ the asymptotic [LOCC](local-operations-and-classical-communication-locc.md) [entanglement cost](distillable-entanglement-and-entanglement-cost.md), $D$ the distance convention, $|\Psi_-\rangle=(|01\rangle-|10\rangle)/\sqrt2\in\mathbb C^2\otimes\mathbb C^2$ the singlet (with $|0\rangle,|1\rangle$ the standard basis of $\mathbb C^2$), and $S$ [von Neumann entropy](../classical-quantum-information/von-neumann-entropy-and-holevo-information.md). The cost uses inputs $|\Psi_-\rangle\langle\Psi_-|^{\otimes m}$ where $m$ is a nonnegative integer counting the input singlets; $m=0$ means no input singlets.

Then

$$
E_F^\infty(\rho)\leq E_C(\rho).
$$

## Depends on

- [Distillable entanglement, entanglement cost and extremal monotone bounds](distillable-entanglement-and-entanglement-cost.md)
- [Local operations and classical communication (LOCC) and separable operations](local-operations-and-classical-communication-locc.md)
- [Von Neumann entropy and Holevo information](../classical-quantum-information/von-neumann-entropy-and-holevo-information.md)
- [Hilbert space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Density matrices, pure states and reduced states](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Fidelity of positive semidefinite matrices](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/root-fidelity.md)

## Proof depends on

- [Tensor-power additivity of entanglement cost](tensor-power-additivity-of-entanglement-cost.md)
- [Entanglement monotones, LOCC monotonicity and asymptotic continuity](entanglement-monotones-and-locc-monotonicity.md)

## Expansion

- Define the entanglement of formation for a bipartite density operator $\omega$ by $E_F(\omega)=\inf_{\{p_i,|\psi_i\rangle\}_{i=1}^{q}} \sum_{i=1}^{q}p_i S\!\left(\operatorname{Tr}_B|\psi_i\rangle\langle\psi_i|\right)$, where $q$ is a positive integer, the vectors $|\psi_i\rangle$ are unit vectors, $p_i\geq0$, $\sum_{i=1}^{q}p_i=1$, and $\omega=\sum_{i=1}^{q}p_i|\psi_i\rangle\langle\psi_i|$. Here $\operatorname{Tr}_B$ is the [partial trace](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md) over the second subsystem and $S$ is the von Neumann entropy of the reduced density operator, with logarithms to base $2$ (Hayden, Horodecki and Terhal, 2001, Section 1).
- Define $E_F^\infty(\rho)=\lim_{n\to\infty}E_F(\rho^{\otimes n})/n$, with $n$ ranging over positive integers (Hayden, Horodecki and Terhal, 2001, Section 2, Theorem 1).
- Prove that the limit $\lim_{n\to\infty}E_F(\rho^{\otimes n})/n$ exists (stated without proof in Hayden, Horodecki and Terhal, 2001, Section 2, paragraph after Theorem 1).
- Define the distance convention $D(\omega,\tau)=2\sqrt{1-F(\omega,\tau)}$ with $F(\omega,\tau)=\operatorname{Tr}\sqrt{\omega^{1/2}\tau\omega^{1/2}}$ for density operators $\omega,\tau$ on the same Hilbert space; $F$ is [square-root fidelity](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/root-fidelity.md) (Hayden, Horodecki and Terhal, 2001, Section 1).
- Define $\eta(x)=-x\log_2 x$ (Hayden, Horodecki and Terhal, 2001, Section 1).
- Prove that $E_F(\mathcal L(\omega)) \le E_F(\omega)$ for every LOCC operation $\mathcal L$ (used without proof in Hayden, Horodecki and Terhal, 2001, Section 1, citing Bennett, DiVincenzo, Smolin and Wootters, 1996).
- Prove that $|E_F(\omega) - E_F(\tau)| \le 5D\log_2\dim\mathcal H + 2\eta(D)$ for sufficiently small $D(\omega,\tau) > 0$ (used without proof in Hayden, Horodecki and Terhal, 2001, Section 1, citing Nielsen, 2000).
- Prove that $E_F(|\Psi_-\rangle\langle\Psi_-|^{\otimes m}) = m$ (stated without proof in Hayden, Horodecki and Terhal, 2001, Section 2, proof of Lemma 3).

## Sources

- P. M. Hayden, M. Horodecki and B. M. Terhal, *The asymptotic entanglement cost of preparing a quantum state*, Journal of Physics A: Mathematical and General 34 (2001), no. 35, 6891–6898, Lemma 3. <https://doi.org/10.1088/0305-4470/34/35/314>
- Authors' open copy of the same paper, arXiv:quant-ph/0008134, Section 2, Lemma 3; Section 1 for the distance convention, the singlet, LOCC monotonicity, and Nielsen's continuity bound. <https://arxiv.org/abs/quant-ph/0008134>
