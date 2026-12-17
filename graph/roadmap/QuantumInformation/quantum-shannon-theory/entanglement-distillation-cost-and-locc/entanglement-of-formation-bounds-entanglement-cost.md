# Entanglement of formation bounds entanglement cost

Let $\mathcal H_A,\mathcal H_B$ be finite-dimensional complex [Hilbert spaces](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md) of positive dimensions, and let $\rho$ be a [density operator](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md) on $\mathcal H_A\otimes\mathcal H_B$.

The asymptotic [LOCC](local-operations-and-classical-communication-locc.md) [entanglement cost](distillable-entanglement-and-entanglement-cost.md) $E_C(\omega)$ of a bipartite density operator $\omega$ uses inputs $|\Psi_-\rangle\langle\Psi_-|^{\otimes m}$, where $|\Psi_-\rangle=(|01\rangle-|10\rangle)/\sqrt2\in\mathbb C^2\otimes\mathbb C^2$ is the singlet (with $|0\rangle,|1\rangle$ the standard basis of $\mathbb C^2$) and $m$ is a nonnegative integer counting the input singlets; $m=0$ means no input singlets.

Suppose a finite ensemble $\{p_i,|\psi_i\rangle\}_{i=1}^{q}$ attains the entanglement of formation of $\rho$, so that

$$
\rho=\sum_{i=1}^{q}p_i|\psi_i\rangle\langle\psi_i|,\qquad
E_F(\rho)=\sum_{i=1}^{q}p_iE_F(|\psi_i\rangle\langle\psi_i|).
$$

Then

$$
E_C(\rho)\leq E_F(\rho).
$$

The hypothesis permits $q=1$ and zero weights.

## Depends on

- [Distillable entanglement, entanglement cost and extremal monotone bounds](distillable-entanglement-and-entanglement-cost.md)
- [Local operations and classical communication (LOCC) and separable operations](local-operations-and-classical-communication-locc.md)
- [Von Neumann entropy and Holevo information](../classical-quantum-information/von-neumann-entropy-and-holevo-information.md)
- [Hilbert space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Density matrices, pure states and reduced states](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Fidelity of positive semidefinite matrices](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/root-fidelity.md)

## Proof depends on

- [Tensor-power additivity of entanglement cost](tensor-power-additivity-of-entanglement-cost.md)
- [Asymptotic reversibility of pure-state entanglement under LOCC (BBPS theorem)](asymptotic-reversibility-for-pure-bipartite-states.md)

## Expansion

- Define the entanglement of formation $E_F(\omega)$ of a bipartite density operator $\omega$ by $E_F(\omega)=\inf_{\{p_i,|\psi_i\rangle\}_{i=1}^{q}} \sum_{i=1}^{q}p_i S\!\left(\operatorname{Tr}_B|\psi_i\rangle\langle\psi_i|\right)$, where $q$ is a positive integer, the vectors $|\psi_i\rangle$ are unit vectors, $p_i\geq0$, $\sum_{i=1}^{q}p_i=1$, and $\omega=\sum_{i=1}^{q}p_i|\psi_i\rangle\langle\psi_i|$, with $\operatorname{Tr}_B$ the [partial trace](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md) over the second subsystem and $S$ the [von Neumann entropy](../classical-quantum-information/von-neumann-entropy-and-holevo-information.md) of the reduced density operator, with logarithms to base $2$ (Hayden, Horodecki and Terhal, 2001, Section 1).
- Define the Bures distance $D(\omega,\tau)=2\sqrt{1-F(\omega,\tau)}$ with $F(\omega,\tau)=\operatorname{Tr}\sqrt{\omega^{1/2}\tau\omega^{1/2}}$ for density operators $\omega,\tau$ on the same Hilbert space, where $F$ is [square-root fidelity](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/root-fidelity.md) (Hayden, Horodecki and Terhal, 2001, Section 1).
- Prove that the strongly typical set of an i.i.d. index sequence has probability tending to 1 and at most $2^{n(H+\delta)}$ elements (used without proof in Hayden, Horodecki and Terhal, 2001, Section 2, proof of Lemma 2, citing Cover and Thomas, Elements of Information Theory, 1991).
- Prove that square-root fidelity is jointly concave (used without proof in Hayden, Horodecki and Terhal, 2001, Section 2, proof of Lemma 2, citing Uhlmann, The ‘transition probability’ in the state space of a ∗-algebra, 1976).
- Prove that the Bures distance satisfies the triangle inequality (used without proof in Hayden, Horodecki and Terhal, 2001, Section 2, proof of Lemma 2).
- Prove that if each state of a finite family can be obtained by LOCC from the same supply of singlets, then so can every convex combination of them (used without proof in Hayden, Horodecki and Terhal, 2001, Section 2, proof of Lemma 2, citing Jonathan and Plenio, 1999).

## Sources

- P. M. Hayden, M. Horodecki and B. M. Terhal, *The asymptotic entanglement cost of preparing a quantum state*, Journal of Physics A: Mathematical and General 34 (2001), no. 35, 6891–6898, Lemma 2 and the paragraph immediately following Lemma 2. <https://doi.org/10.1088/0305-4470/34/35/314>
- Authors' open copy of the same paper, arXiv:quant-ph/0008134, Section 2, Lemma 2 and the paragraph immediately following Lemma 2; Section 1 for the distance convention and the singlet. <https://arxiv.org/abs/quant-ph/0008134>
