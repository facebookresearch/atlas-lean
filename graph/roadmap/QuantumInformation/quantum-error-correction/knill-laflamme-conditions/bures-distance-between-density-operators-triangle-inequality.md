# The Bures distance between density operators satisfies the triangle inequality

**Lemma.** Let $\iota$ be a finite index set, let $\sigma$, $\tau$ and $\omega$ be [density operators](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md) on $\mathbb C^\iota$, and let $F$ be the [fidelity](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/root-fidelity.md). Then

$$
\sqrt{1 - F(\sigma,\omega)} \le \sqrt{1 - F(\sigma,\tau)} + \sqrt{1 - F(\tau,\omega)}.
$$

## Depends on

- [Density matrices, pure states and reduced states](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Fidelity of positive semidefinite matrices](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/root-fidelity.md)

## Proof depends on

- [Purification and unitary equivalence of purifications](../../quantum-foundations/purification-and-unitary-equivalence-of-purifications.md)
- [Uhlmann's theorem in local-unitary form for arbitrary bipartite vectors](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/uhlmann-local-unitary-attainment.md)

## Expansion

A good expansion adds and links a page stating that $\sqrt{2(1 - F(\sigma,\tau))}$ is the least distance $\|u - v\|$ between unit vectors $u$ and $v$ of $\mathbb C^\iota \otimes \mathbb C^\iota$ whose partial traces over the second factor are $\sigma$ and $\tau$.

## Sources

- Cédric Bény and Ognyan Oreshkov, "General conditions for approximate quantum error correction and near-optimal recovery channels", *Physical Review Letters* 104, 120501 (2010), doi:[10.1103/PhysRevLett.104.120501](https://doi.org/10.1103/PhysRevLett.104.120501) (not read; unverified); read in arXiv:0907.5391v4, <https://arxiv.org/abs/0907.5391v4>, whose equation numbers and page numbers are used: p. 3, where the distance $\sqrt{1 - F_\rho}$ between channels, built on the entanglement fidelity, is called the Bures distance, with a citation of D. Bures, *Transactions of the American Mathematical Society* 135, 199 (1969) (not read; unverified).

The lemma and its proof are derived here.
