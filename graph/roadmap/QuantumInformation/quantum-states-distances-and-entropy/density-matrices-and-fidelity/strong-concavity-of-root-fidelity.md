# Strong concavity of root fidelity

Let $I$ be a finite nonempty set, and let $p=(p_i)_{i\in I}$ and $q=(q_i)_{i\in I}$ be probability vectors, so their entries are nonnegative and each vector has sum one. Fix a nonzero finite-dimensional complex Hilbert space $H$ and density matrices $\rho_i,\sigma_i$ on $H$ for $i\in I$. For the unsquared fidelity $f(\rho,\sigma)=\|\sqrt{\rho}\sqrt{\sigma}\|_1$,

$$
f\!\left(\sum_{i\in I}p_i\rho_i,\sum_{i\in I}q_i\sigma_i\right)
\ge \sum_{i\in I}\sqrt{p_i q_i}\,f(\rho_i,\sigma_i).
$$

The two weight vectors may differ. A zero weight on either side makes the corresponding summand on the right zero.

## Depends on

- [Nonnegative coordinates with unit sum](../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/the-standard-simplex/nonnegative-coordinates-with-unit-sum.md)
- [Density matrices, pure states and reduced states](density-matrices-and-reduced-states.md)
- [Fidelity of positive semidefinite matrices](root-fidelity.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Purification and unitary equivalence of purifications](../../quantum-foundations/purification-and-unitary-equivalence-of-purifications.md), with one common auxiliary space
- [Uhlmann's theorem in local-unitary form](uhlmann-local-unitary-attainment.md), to align each pair of purifications and bound the overlap of the two sums
- [Right partial trace of a rank-one matrix](../../../LinearAlgebra/linear-maps-and-duality/partial-trace/partial-trace-right-vec-mul-vec-star.md), to discard the orthogonal labels of the summands

## Expansion

- A verified reference for the inequality with two possibly different probability vectors.

## Sources

- Cédric Bény and Ognyan Oreshkov, *General conditions for approximate quantum error correction and near-optimal recovery channels*, Physical Review Letters **104**, 120501 (2010), doi:10.1103/PhysRevLett.104.120501; arXiv:0907.5391v4, p. 2, for the use of strong concavity in the proof of Theorem 1 (not read; unverified).

The statement in this form is derived here.
