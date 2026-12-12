# Discriminants of power bases

For a power basis of a finite separable field extension, the discriminant can be computed from the trace matrix, from the squared differences between the distinct conjugates of its generator, or from the signed norm of the minimal polynomial’s derivative evaluated at that generator. For example, if $u$ is a root of $X^3-X-1$ over $\mathbb Q$, the discriminant of $(1,u,u^2)$ is $-23$ (Milne, Example 2.36, p. 38). The object being computed here is the discriminant of the displayed family.

## From traces to a determinant

- [The trace matrix of an indexed family](trace-matrix.md)
- [The matrix of a family evaluated by algebra maps](matrix-of-algebra-maps.md)
- [The trace matrix as a product of an embedding matrix and its transpose](trace-matrix-from-embeddings.md)
- [The discriminant of a family as the square of an embedding determinant](discriminant-from-embeddings.md)

## For a power basis

- [Evaluating a power basis gives a transposed Vandermonde matrix](vandermonde-matrix.md)
- [The discriminant of a power basis from differences of conjugates](product-of-conjugate-differences.md)
- [The discriminant of a power basis as a signed norm](norm-of-the-derivative.md)

## Related reading

- [Discriminants under a change of basis](../../discriminant-change-of-basis.md)
- [Discriminant and nondegeneracy of the trace form](../../tale-algebras-and-the-trace-form/discr-ne-zero-iff-trace-form-nondegenera.md)
- [Trace as a sum over the embeddings of a separable extension](https://github.com/facebookresearch/atlas-lean/blob/da074641828462a2cf90a1c2109a50bbebe4dfac/graph/roadmap/RingTheory/algebras-and-differentials/norm-and-trace-of-algebras/trace-sum-of-embeddings.md)
- [Norm as a product over the embeddings of a separable extension](https://github.com/facebookresearch/atlas-lean/blob/da074641828462a2cf90a1c2109a50bbebe4dfac/graph/roadmap/RingTheory/algebras-and-differentials/norm-and-trace-of-algebras/norm-product-of-embeddings.md)

## Sources

- J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), v3.08 (19 July 2020), Chapter 2, Corollary 2.20 (p. 32), the definition preceding Lemma 2.23 (p. 33), Proposition 2.26 (p. 34), Proposition 2.34 (p. 37), and Example 2.36 (p. 38).
- Reed College, [*Math 361: Discriminants*](https://people.reed.edu/~davidp/361/lectures/03wed.pdf), Wednesday of Week 3, PDF of 8 February 2023, Vandermonde matrix, p. 1, and proof of Theorem 1, p. 3.
