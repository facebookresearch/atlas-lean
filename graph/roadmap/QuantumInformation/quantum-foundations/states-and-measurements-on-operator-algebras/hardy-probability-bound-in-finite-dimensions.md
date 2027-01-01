# Device-independent bound on the Hardy probability

In every finite dimension, with any state and any measurements, the Hardy probability compatible with Hardy's conditions is at most $(5\sqrt 5 - 11)/2$.

**Theorem (Rabelo, Zhi and Scarani).** Let $P$ be a finite-dimensional quantum behaviour, in the sense of [Hardy's conditions and the Hardy probability](hardy-conditions.md): any finite-dimensional Hilbert spaces $H_A$ and $H_B$, any density operator on $H_A \otimes H_B$ and any two-outcome measurements given by positive operators. If $P$ satisfies Hardy's conditions, then

$$P(1, 1 \mid 0, 0) \le \frac{5\sqrt 5 - 11}{2}.$$

The bound is attained already by two qubits: [the largest Hardy probability for two qubits](two-qubit-hardy-maximum.md).

## Expansion

- A check of the statement against Theorem 1 and its proof in Rabelo, Zhi and Scarani, in particular the scope of the bound for mixed states and arbitrary binary positive-operator-valued measurements.

## Depends on

- [Hardy's conditions and the Hardy probability](hardy-conditions.md)
- [Density matrices, pure states and reduced states](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Positive-operator-valued measurements and the Born rule](../../quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md)

## Proof depends on

- [Every finite-dimensional real or complex inner product space has an orthonormal basis](../../../Analysis/hilbert-spaces/orthonormal-basis-existence-finite-dimensional.md)
- [Spectral theorem for Hermitian matrices](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-hermitian-matrices.md): a pure-state decomposition of the density operator.
- [Diagonal inner products sum to the trace](../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/trace-in-an-orthonormal-basis/diagonal-inner-products-sum-to-the-trace.md): the state weights in an eigenbasis.
- [Naimark dilation of a POVM](../../quantum-operations/povms-and-measurement-readout/naimark-dilation.md): the same embedding for both settings of each party.
- [Closed subspaces as ranges of orthogonal projections](../../../Analysis/hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md)
- [Jordan's lemma for two orthogonal projections](../../../Analysis/hilbert-spaces/hilbert-projection-theorem/jordan-s-lemma-for-two-orthogonal-projections.md): common invariant lines and planes for the two outcome-$1$ projections on each side.
- [Orthonormal basis of a completed Hilbert tensor product](../../../Analysis/hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/cartesian-hermite-eigenbases/orthonormal-basis-of-tensor-product.md): orthogonal pairs of local blocks.
- [Joint Born rule for local projective measurements](../joint-projective-born-rule.md)
- [The quadratic form of an orthogonal projection](../../../Analysis/hilbert-spaces/hilbert-projection-theorem/quadratic-form-of-an-orthogonal-projection.md): nonnegativity of each block probability.
- [The largest Hardy probability for two qubits is (5√5 − 11)/2](two-qubit-hardy-maximum.md)

## Sources

- R. Rabelo, L. Y. Zhi and V. Scarani, "Device-independent bounds for Hardy's experiment", Physical Review Letters 109 (2012), 180401, https://doi.org/10.1103/PhysRevLett.109.180401; arXiv:1205.3280v2, Theorem 1 and its proof (not read; unverified).
