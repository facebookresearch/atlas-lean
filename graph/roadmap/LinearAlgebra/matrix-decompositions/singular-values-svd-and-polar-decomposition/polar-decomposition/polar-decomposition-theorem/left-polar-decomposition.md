# Left polar decomposition on a complex Euclidean space

Let $H$ be a finite-dimensional complex inner product space, possibly of dimension zero, and let $Z:H\to H$ be linear. There exist linear operators $P,W:H\to H$, with $P$ positive semidefinite and $W$ unitary, such that

$$
Z=PW.
$$

Here $W^*W=WW^*=I_H$, where $*$ denotes the adjoint and $I_H$ the identity on $H$. No invertibility of $Z$ is required.

## Depends on

- [Linear map](../../../../../Algebra/modules/linear-map.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../../../../Analysis/operator-theory/bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)
- [Positive operator on a real or complex inner product space](../../../../../Analysis/operator-theory/bounded-operators/positive-operator-hilbert.md)

## Proof depends on

- [Existence of an orthonormal basis in finite dimension](../../../../../Analysis/hilbert-spaces/orthonormal-basis-existence-finite-dimensional.md)
- [Matrix entries in an orthonormal basis](../../../../../Analysis/operator-theory/bounded-operators/adjoints-projections-and-block-operators/orthonormal-basis-matrix-entries.md)
- [Polar decomposition of a complex square matrix](exists-unitary-group-pos-semidef.md): the matrix of $Z^*$.
- [Positivity in an orthonormal basis](../../../../../Analysis/operator-theory/bounded-operators/adjoints-projections-and-block-operators/pos-semidef-to-matrix-iff.md): positivity of $P$.
- [Adjoint of a composition of bounded operators](../../../../../Analysis/operator-theory/bounded-operators/adjoints-projections-and-block-operators/adjoint-comp.md): order of the factors.

## Sources

- ATLAS, `Matrix.exists_unitaryGroup_posSemidef` in `MathlibExt.LinearAlgebra.Matrix.Factorizations.Polar` (square matrices, with the unitary factor on the left).
- [J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author's copy of 21 March 2019), Chapter 1, equation (1.158), p. 30][watrous2018theory] (not read; unverified).

[watrous2018theory]: https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf
