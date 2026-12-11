# Base change of finite products of algebras

A tuple in a product algebra has one projection for each factor. Tensor these projections with an algebra $A$ over the base semiring $R$: the resulting algebra map compares tensoring the whole product with tensoring each factor. When the family is finite, the comparison is invertible and respects multiplication and the unit, with no finiteness assumption on $A$. For an arbitrary family the coordinate map is still defined; invertibility is a separate question.

## From a product to its coordinates

- [The comparison map for any product of algebras](coordinate-comparison.md)
- [Tensoring with an algebra preserves a finite product of algebras](finite-product-equivalence.md)
- [A pure tensor under the finite-product isomorphism](coordinates-of-a-pure-tensor.md)

## Copies of the scalar algebra

- [Changing coefficients in a finite product of copies of the base](finite-powers-of-the-base.md)
- [The entries of a scalar tuple act separately on the tensor factor](coordinates-of-a-scalar-tuple.md)

## Two factors

- [Base change of a binary algebra product](two-algebra-factors.md)
- [Recovering a tensor from two coordinates with the same left factor](recovering-a-binary-pure-tensor.md)

## Related results

- [Pi Right Finite Factor](../../../../LinearAlgebra/multilinear-algebra/tensor-algebra-maps-and-finite-projective-produc/pi-right-finite-factor.md)
- [Tensoring distributes over an indexed direct sum](https://github.com/facebookresearch/atlas-lean/blob/1298d9c291564daeef9a4db099fac3d542983100/graph/roadmap/LinearAlgebra/multilinear-algebra/tensor-products-and-extension-of-scalars/tensor-products-of-modules/direct-sums.md)
- [A complete family of central idempotents splits a semiring](https://github.com/facebookresearch/atlas-lean/blob/7e270bd7a3851ef00b5001d61a42df8540f42901/graph/roadmap/RingTheory/ideals-and-constructions/products-of-rings-and-fields/central-idempotents-split-a-semiring.md)

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (8.5), Proposition (8.6) and Corollary (8.13), pp. 49–51, for the underlying module constructions; (8.22), p. 53, for the algebra multiplication on tensors of commutative algebras.
- J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), v3.08 (19 July 2020), Chapter 1, “Review of tensor products”, pp. 21–22, for the direct-sum formula for modules and its use in the proof of Theorem 1.15.
