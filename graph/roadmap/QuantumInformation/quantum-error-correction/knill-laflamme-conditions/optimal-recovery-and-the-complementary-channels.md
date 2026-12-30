# Optimal recovery and the complementary channels

**Theorem (Bény and Oreshkov).** Let $A$, $B$ and $B'$ be finite-dimensional complex Hilbert spaces, $\mathcal N$ a quantum channel from operators on $A$ to operators on $B$ and $\mathcal M$ one from operators on $A$ to operators on $B'$, and let $\widehat{\mathcal N}$ and $\widehat{\mathcal M}$, with environments $\mathcal E$ and $\mathcal E'$, be [complementary](../../quantum-shannon-theory/quantum-channel-capacities/coherent-information-and-complementary-channel.md) to $\mathcal N$ and $\mathcal M$. Then

$$
\max_{\mathcal R} F(\mathcal R\mathcal N,\mathcal M) = \max_{\mathcal R'} F(\widehat{\mathcal N},\mathcal R'\widehat{\mathcal M}),
$$

where $\mathcal R$ ranges over the quantum channels from operators on $B$ to operators on $B'$, $\mathcal R'$ over those from operators on $\mathcal E'$ to operators on $\mathcal E$, and $F$ is the [worst-case entanglement fidelity](entanglement-fidelity-and-bures-distance-between-channels.md). In terms of the worst-case Bures distance, $\min_{\mathcal R} d(\mathcal R\mathcal N,\mathcal M) = \min_{\mathcal R'} d(\widehat{\mathcal N},\mathcal R'\widehat{\mathcal M})$.

## Depends on

- [Quantum channel](../../quantum-operations/quantum-channel.md)
- [Complementary channel and coherent-information representation](../../quantum-shannon-theory/quantum-channel-capacities/coherent-information-and-complementary-channel.md)
- [Entanglement fidelity and Bures distance between quantum channels](entanglement-fidelity-and-bures-distance-between-channels.md)

## Proof depends on

- [Uhlmann's theorem](../../quantum-states-distances-and-entropy/uhlmann-s-theorem.md)
- [Uhlmann's theorem in local-unitary form for arbitrary bipartite vectors](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/uhlmann-local-unitary-attainment.md)
- [Purification and unitary equivalence of purifications](../../quantum-foundations/purification-and-unitary-equivalence-of-purifications.md)
- [Finite-dimensional Stinespring dilation of a quantum channel](../../../Analysis/operator-algebras/completely-positive-maps-and-kraus-families/finite-dimensional-stinespring-dilation.md)
- [Exists unitary mul eq of isometry](../../../LinearAlgebra/matrix-algebra/unitary-between/exists-unitary-mul-eq-of-isometry.md)
- [Trace norm and trace distance](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/trace-norm-and-trace-distance.md)
- [A saddle point for a semicontinuous payoff](../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/sion-s-minimax-theorem/a-saddle-point-for-a-semicontinuous-payoff.md)

## Expansion

A good expansion adds pages, with the source's locators, for the inequality the source calls strong concavity of the fidelity (p. 2) and for the bound $|\operatorname{Tr}(XA)|\le\|X\|_1$ for complex square matrices $X$ and $A$ with $A$ of operator norm at most $1$ (p. 2), and links them here.

## Sources

- Cédric Bény and Ognyan Oreshkov, "General conditions for approximate quantum error correction and near-optimal recovery channels", *Physical Review Letters* 104, 120501 (2010), doi:[10.1103/PhysRevLett.104.120501](https://doi.org/10.1103/PhysRevLett.104.120501) (not read; unverified); read in arXiv:0907.5391v4, <https://arxiv.org/abs/0907.5391v4>, whose equation numbers and page numbers are used: p. 2, Theorem 1 with Eq. (3) and its proof (pp. 2–3); p. 3, the first sentence of the proof of Corollary 3 (the form in terms of $d$).
