# Tensor-power additivity of entanglement cost

Let $\mathcal H_A,\mathcal H_B$ be finite-dimensional complex [Hilbert spaces](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md) of positive dimensions, and let $\rho$ be a [density operator](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md) on $\mathcal H_A\otimes\mathcal H_B$. For every positive integer $k$,

$$
E_C(\rho^{\otimes k})=kE_C(\rho).
$$

The asymptotic LOCC entanglement cost $E_C(\omega)$ of a bipartite density operator $\omega$ uses inputs $|\Psi_-\rangle\langle\Psi_-|^{\otimes m}$, where $|\Psi_-\rangle$ is the singlet in $\mathbb C^2\otimes\mathbb C^2$ and $m$ is a nonnegative integer counting the input singlets; $m=0$ means no input singlets. Its operational definition is given on [Distillable entanglement, entanglement cost and extremal monotone bounds](distillable-entanglement-and-entanglement-cost.md). The distance convention is

$$
D(\omega,\tau)=2\sqrt{1-F(\omega,\tau)},\qquad
F(\omega,\tau)=\operatorname{Tr}\sqrt{\omega^{1/2}\tau\omega^{1/2}},
$$

for density operators $\omega,\tau$ on the same Hilbert space; $F$ is [square-root fidelity](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/root-fidelity.md).

## Depends on

- [Distillable entanglement, entanglement cost and extremal monotone bounds](distillable-entanglement-and-entanglement-cost.md)
- [Local operations and classical communication (LOCC) and separable operations](local-operations-and-classical-communication-locc.md)
- [Hilbert space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Density matrices, pure states and reduced states](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Fidelity of positive semidefinite matrices](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/root-fidelity.md)

## Proof depends on

- The operational definition of entanglement cost on [Distillable entanglement, entanglement cost and extremal monotone bounds](distillable-entanglement-and-entanglement-cost.md).
- The source's assertion that the set of LOCC operations is closed, its argument that the output block length can be arbitrarily large, repetition of an exact finite-block protocol, and discarding subsystems without increasing the Bures approximation error (authors' open copy, Section 2, proof of Lemma 1).

## Expansion

Proof inputs: the source's LOCC-closedness assertion, the arbitrarily-large-block argument that uses it, repetition of an exact protocol, and the error bound after discarding subsystems. The statement includes $k=1$ and excludes $k=0$.

## Sources

- P. M. Hayden, M. Horodecki and B. M. Terhal, *The asymptotic entanglement cost of preparing a quantum state*, Journal of Physics A: Mathematical and General 34 (2001), no. 35, 6891–6898, Lemma 1. <https://doi.org/10.1088/0305-4470/34/35/314>
- Authors' open copy of the same paper, arXiv:quant-ph/0008134, Section 2, Lemma 1; Section 1 for the distance convention. <https://arxiv.org/abs/quant-ph/0008134>
