# Uhlmann's theorem

Let $\rho, \sigma$ be density operators on $\mathcal{X}$ and let $\mathcal{Y}$ be a space with
$\dim\mathcal{Y} \ge \max(\operatorname{rank}\rho, \operatorname{rank}\sigma)$. For every purification
$u \in \mathcal{X} \otimes \mathcal{Y}$ of $\rho$,

$$F(\rho, \sigma) = \max\{ |\langle u, v\rangle| : v \in \mathcal{X} \otimes \mathcal{Y} \text{ a purification of } \sigma\}.$$

## Expansion

- The two vectorization identities used in the proof, Watrous (2019), Chapter 1, equations (1.131) and (1.132), p. 24, are linked below to Mathlib's column-stacking results. The translation between the two conventions (an index swap and an entrywise conjugate) is not taken from a source. A source that proves both identities for rectangular operators in Watrous's convention would settle them.

## Depends on

- [Fidelity of positive semidefinite matrices](density-matrices-and-fidelity/root-fidelity.md)
- [Purification and unitary equivalence of purifications](../quantum-foundations/purification-and-unitary-equivalence-of-purifications.md)

## Proof depends on

- [Polar decomposition of a complex square matrix](../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/polar-decomposition/polar-decomposition-theorem/exists-unitary-group-pos-semidef.md)
- [Trace norm and trace distance](density-matrices-and-fidelity/trace-norm-and-trace-distance.md): isometry invariance and the unitary variational formula, with the maximising unitary rotated by a scalar to pass from the real part to the absolute value
- [Purification and unitary equivalence of purifications](../quantum-foundations/purification-and-unitary-equivalence-of-purifications.md): unitary equivalence of purifications
- [Operator-vector correspondence](operator-vector-correspondence.md)
- [Partial trace of vectorized operators](partial-trace-of-vectorized-operators.md)
- [Fidelity of operator products](fidelity-of-operator-products.md)
- [Unitary evolution and elementary gates](../quantum-foundations/unitary-evolution-and-elementary-gates.md)
- [Vectorization of a matrix](../../LinearAlgebra/matrix-algebra/kronecker-products-and-vectorization/vec.md):
  for a linear map $A:\mathcal Y\to\mathcal X$, the vector $\operatorname{vec}(A)$ in the operator-vector
  correspondence stacks the columns of $A^{\mathsf T}$, with the $\mathcal X$ index first.
- [Kronecker product acting on a vectorized matrix](../../LinearAlgebra/matrix-algebra/kronecker-products-and-vectorization/kronecker-mul-vec-vec.md):
  the case of the identity $I_{\mathcal X}$ on the first factor and a unitary $U$ on the second,
  $(I_{\mathcal X}\otimes U)\operatorname{vec}(A)=\operatorname{vec}(AU^{\mathsf T})$,
  with the ordinary transpose in the standard basis, not the adjoint.
- [Dot product of vectorized matrices](../../LinearAlgebra/matrix-algebra/kronecker-products-and-vectorization/vec-dot-product-vec.md):
  for linear maps $A,B:\mathcal Y\to\mathcal X$, the inner product is
  $\langle\operatorname{vec}(A),\operatorname{vec}(B)\rangle=\operatorname{Tr}(A^*B)$, where $A^*$ is the adjoint.
  The bilinear dot product uses the column stacks of the entrywise conjugate $\overline A$ and of $B$,
  with the same index swap on both vectors.

## Sources

- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy), Theorem 3.22. <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>
- M. M. Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, Theorem 9.2.1. <https://arxiv.org/pdf/1106.1445v8>
- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy of 21 March 2019),
  equations (1.5), (1.81) and (1.127)–(1.128), pp. 3, 15 and 23, for the conventions;
  (1.131)–(1.132), p. 24, for the two identities stated without proof; and (3.146), p. 152, for their use in Theorem 3.22.
- A. Gilchrist, D. R. Terno and C. J. Wood, *Vectorization of quantum operations and its use*,
  [arXiv:0911.2539v2](https://arxiv.org/abs/0911.2539v2) (2011), §II.B, pp. 2–4:
  row stacking, the calculation of the inner product for square matrices in (25), and the rectangular product
  identity in (36) and Lemma 1, (39)–(40).
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
  `Mathlib/LinearAlgebra/Matrix/Vec.lean`, `Matrix.vec` and `Matrix.vec_transpose` (lines 40–46),
  `Matrix.vec_dotProduct_vec` and `Matrix.star_vec_dotProduct_vec` (lines 85–98),
  and `Matrix.kronecker_mulVec_vec` (lines 151–153),
  for the column-stacking identities for rectangular matrices; `Mathlib/Data/Matrix/Mul.lean`,
  `comp_equiv_dotProduct_comp_equiv` (lines 146–149), for simultaneous reindexing.
