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
- [Trace pairing with a contraction](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/trace-pairing-with-a-contraction.md): optimizing a purification overlap over the operator norm unit ball.
- [Fidelity of positive semidefinite matrices](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/root-fidelity.md): the unsquared convention for positive operators of trace at most one.
- [Strong concavity of root fidelity](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/strong-concavity-of-root-fidelity.md): completing a trace-nonincreasing operation to a channel.
- [Spectral theorem for Hermitian matrices](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-hermitian-matrices.md): the positive defect of a contraction.
- [Partial trace over the first factor](../../../LinearAlgebra/linear-maps-and-duality/partial-trace/partial-trace-left.md) and [over the second factor](../../../LinearAlgebra/linear-maps-and-duality/partial-trace/partial-trace-right.md): discarding the auxiliary space on either side of the comparison.
- [Trace of a product in either order](../../../LinearAlgebra/linear-maps-and-duality/trace-of-a-linear-map/trace-mul-comm.md), for the trace lost by a contraction
- [Orthonormal bases in finite dimensions](../../../Analysis/hilbert-spaces/orthonormal-basis-existence-finite-dimensional.md), for a common auxiliary space for the recovery channels
- [Heine–Borel theorem](../../../Topology/metric-spaces/heine-borel.md): compactness of the density matrices and contraction balls in fixed finite dimensions.
- [Extreme value theorem](../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md), for attainment of the outer maximum
- [A saddle point for a semicontinuous payoff](../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/sion-s-minimax-theorem/a-saddle-point-for-a-semicontinuous-payoff.md)

## Sources

- Cédric Bény and Ognyan Oreshkov, "General conditions for approximate quantum error correction and near-optimal recovery channels", *Physical Review Letters* 104, 120501 (2010), doi:[10.1103/PhysRevLett.104.120501](https://doi.org/10.1103/PhysRevLett.104.120501) (not read; unverified); read in arXiv:0907.5391v4, <https://arxiv.org/abs/0907.5391v4>, whose equation numbers and page numbers are used: p. 2, Theorem 1 with Eq. (3) and its proof (pp. 2–3); p. 3, the first sentence of the proof of Corollary 3 (the form in terms of $d$).
