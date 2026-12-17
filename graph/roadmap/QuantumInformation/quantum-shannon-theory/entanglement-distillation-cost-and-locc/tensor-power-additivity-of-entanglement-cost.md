# Tensor-power additivity of entanglement cost

Let $\mathcal H_A,\mathcal H_B$ be finite-dimensional complex [Hilbert spaces](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md) of positive dimensions, and let $\rho$ be a [density operator](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md) on $\mathcal H_A\otimes\mathcal H_B$. For every positive integer $k$,

$$
E_C(\rho^{\otimes k})=kE_C(\rho).
$$

The statement includes $k=1$ and excludes $k=0$.

Let $E_C$ be the asymptotic [LOCC](local-operations-and-classical-communication-locc.md) [entanglement cost](distillable-entanglement-and-entanglement-cost.md), $D$ the distance convention, and $|\Psi_-\rangle=(|01\rangle-|10\rangle)/\sqrt2\in\mathbb C^2\otimes\mathbb C^2$ the singlet (with $|0\rangle,|1\rangle$ the standard basis of $\mathbb C^2$). The cost uses inputs $|\Psi_-\rangle\langle\Psi_-|^{\otimes m}$ where $m$ is a nonnegative integer counting the input singlets; $m=0$ means no input singlets.

## Depends on

- [Distillable entanglement, entanglement cost and extremal monotone bounds](distillable-entanglement-and-entanglement-cost.md)
- [Local operations and classical communication (LOCC) and separable operations](local-operations-and-classical-communication-locc.md)
- [Hilbert space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Density matrices, pure states and reduced states](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Fidelity of positive semidefinite matrices](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/root-fidelity.md)

## Proof depends on

None.

## Expansion

- Define the distance convention $D(\omega,\tau)=2\sqrt{1-F(\omega,\tau)}$ with $F(\omega,\tau)=\operatorname{Tr}\sqrt{\omega^{1/2}\tau\omega^{1/2}}$ for density operators $\omega,\tau$ on the same Hilbert space; $F$ is [square-root fidelity](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/root-fidelity.md) (Hayden, Horodecki and Terhal, 2001, Section 1).
- Prove that if for fixed $\epsilon,\delta>0$ and $N$ it is impossible to choose $n\geq N$, $m$, and ${\cal L}$ in the closure $\overline{\mathrm{LOCC}}$ of LOCC with $|E_C(\rho)-m/n|\leq\delta$ and $D({\cal L}(|\Psi_-\rangle\langle\Psi_-|^{\otimes m}),\rho^{\otimes n})\leq\epsilon$, then there exist $n<N$, $m$, and ${\cal L}$ in the closure $\overline{\mathrm{LOCC}}$ of LOCC with $E_C(\rho)=m/n$ and ${\cal L}(|\Psi_-\rangle\langle\Psi_-|^{\otimes m})=\rho^{\otimes n}$ (stated without proof in Hayden, Horodecki and Terhal, 2001, Section 2, proof of Lemma 1).

## Sources

- P. M. Hayden, M. Horodecki and B. M. Terhal, *The asymptotic entanglement cost of preparing a quantum state*, Journal of Physics A: Mathematical and General 34 (2001), no. 35, 6891–6898, Lemma 1. <https://doi.org/10.1088/0305-4470/34/35/314>
- Authors' open copy of the same paper, arXiv:quant-ph/0008134, Section 2, Lemma 1; Section 1 for the distance convention and the singlet. <https://arxiv.org/abs/quant-ph/0008134>
