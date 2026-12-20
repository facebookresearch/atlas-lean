# Base change of finite products of algebras

Let $R$ and $S$ be commutative semirings with $S$ an $R$-algebra, and let the unital associative semiring $A$ carry compatible $S$- and $R$-algebra structures. Given a finite index set $I$ with decidable equality and a unital associative $R$-algebra $B_i$ for each $i$, the coordinate projections induce an $S$-algebra isomorphism

$$A\otimes_R\prod_{i\in I}B_i\;\cong\;\prod_{i\in I}(A\otimes_R B_i).$$

The $S$-action is through $A$. Only the index set must be finite, and it may be empty.

## Idea

On a pure tensor the comparison uses the same left factor in each coordinate and projects the right factor. For a finite product one can combine elements supported at the individual coordinates to construct the inverse; the coordinate map itself does not require finiteness.

Related reading: [Pi Right Finite Factor](../../../../../LinearAlgebra/multilinear-algebra/tensor-symmetric-powers-algebras-and-finite-tensor-families/tensor-algebra-maps-and-finite-projective-produc/pi-right-finite-factor.md), [Tensoring distributes over an indexed direct sum](../../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/direct-sums.md).

## Statements

- [Tensoring with an algebra preserves a finite product of algebras](finite-product-equivalence.md)
- [The comparison map for any product of algebras](coordinate-comparison.md) — defines the forward map even when there are infinitely many factors.
- [A pure tensor under the finite-product isomorphism](coordinates-of-a-pure-tensor.md) — computes the image of an elementary tensor.
- [Changing coefficients in a finite product of copies of the base](finite-powers-of-the-base.md) — specializes each right factor to the base semiring.
- [The entries of a scalar tuple act separately on the tensor factor](coordinates-of-a-scalar-tuple.md) — describes how the scalar at each index acts on the left factor.
- [Base change of a binary algebra product](two-algebra-factors.md) — gives the comparison for a binary product.
- [Recovering a tensor from two coordinates with the same left factor](recovering-a-binary-pure-tensor.md) — computes the inverse when two coordinates share a left tensor factor.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (8.5), Proposition (8.6) and Corollary (8.13), pp. 49–51, for the underlying module constructions; (8.22), p. 53, for the algebra multiplication on tensors of commutative algebras.
- J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), v3.08 (19 July 2020), Chapter 1, pp. 21–22, for the direct-sum formula for modules and its use in the proof of Theorem 1.15.
