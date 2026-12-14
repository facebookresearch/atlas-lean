# Regularized entanglement of formation is bounded by entanglement cost

Let $\mathcal H_A,\mathcal H_B$ be finite-dimensional complex [Hilbert spaces](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md) of positive dimensions, and let $\rho$ be a [density operator](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md) on $\mathcal H_A\otimes\mathcal H_B$.

For a bipartite density operator $\omega$, its entanglement of formation is

$$
E_F(\omega)=\inf_{\{p_i,|\psi_i\rangle\}_{i=1}^{q}}
\sum_{i=1}^{q}p_i S\!\left(\operatorname{Tr}_B|\psi_i\rangle\langle\psi_i|\right),
$$

where $q$ is a positive integer, the vectors $|\psi_i\rangle$ are unit vectors, $p_i\geq0$, $\sum_{i=1}^{q}p_i=1$, and $\omega=\sum_{i=1}^{q}p_i|\psi_i\rangle\langle\psi_i|$. Here $\operatorname{Tr}_B$ is the [partial trace](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md) over the second subsystem and $S$ is the von Neumann entropy of the reduced density operator, with logarithms to base $2$. Write $E_F^\infty(\rho)=\lim_{n\to\infty}E_F(\rho^{\otimes n})/n$, with $n$ ranging over positive integers.

The asymptotic LOCC entanglement cost $E_C(\omega)$ of a bipartite density operator $\omega$ uses inputs $|\Psi_-\rangle\langle\Psi_-|^{\otimes m}$, where $|\Psi_-\rangle$ is the singlet in $\mathbb C^2\otimes\mathbb C^2$ and $m$ is a nonnegative integer counting the input singlets; $m=0$ means no input singlets. Its operational definition is given on [Distillable entanglement, entanglement cost and extremal monotone bounds](distillable-entanglement-and-entanglement-cost.md). The distance convention is

$$
D(\omega,\tau)=2\sqrt{1-F(\omega,\tau)},\qquad
F(\omega,\tau)=\operatorname{Tr}\sqrt{\omega^{1/2}\tau\omega^{1/2}},
$$

for density operators $\omega,\tau$ on the same Hilbert space; $F$ is [square-root fidelity](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/root-fidelity.md).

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

- [Tensor-power additivity of entanglement cost](tensor-power-additivity-of-entanglement-cost.md), specifically its proof's arbitrarily-large-block argument.
- [Entanglement monotones, LOCC monotonicity and asymptotic continuity](entanglement-monotones-and-locc-monotonicity.md).
- LOCC monotonicity of entanglement of formation and Nielsen's continuity bound as cited in Section 1 of the authors' open copy.
- The entanglement of formation of a tensor power of singlets and the existence of the regularized limit used in the contradiction argument (authors' open copy, Section 2, proof of Lemma 3).

## Expansion

The source uses LOCC monotonicity $E_F(\omega)\geq E_F(\mathcal L(\omega))$ for a density operator $\omega$ and an LOCC operation $\mathcal L$, and Nielsen's bound

$$
|E_F(\omega)-E_F(\tau)|
\leq 5D(\omega,\tau)\log_2\dim\mathcal H
+2\eta(D(\omega,\tau)),
\qquad \eta(x)=-x\log_2x,
$$

where $\omega,\tau$ are supported on $\mathcal H$ and the distance is sufficiently small (authors' open copy, Section 1). Prove LOCC monotonicity of $E_F$ and Nielsen's bound, including the zero-distance case without an undefined value of $x\log_2x$.

Proof inputs: the singlet entanglement value and the regularized limit used by the source. Justify the source's passage from a non-strict rate approximation to the strict singlet-resource inequality in its contradiction argument (authors' open copy, Section 2, proof of Lemma 3).

## Sources

- P. M. Hayden, M. Horodecki and B. M. Terhal, *The asymptotic entanglement cost of preparing a quantum state*, Journal of Physics A: Mathematical and General 34 (2001), no. 35, 6891–6898, Lemma 3. <https://doi.org/10.1088/0305-4470/34/35/314>
- Authors' open copy of the same paper, arXiv:quant-ph/0008134, Section 2, Lemma 3; Section 1 for the distance convention, LOCC monotonicity, and Nielsen's continuity bound. <https://arxiv.org/abs/quant-ph/0008134>
