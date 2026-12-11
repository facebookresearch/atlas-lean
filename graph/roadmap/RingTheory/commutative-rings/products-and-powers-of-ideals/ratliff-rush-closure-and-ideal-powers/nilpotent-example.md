# The colon union and eventual powers can differ without regularity

Let $F$ be a field and let $R=F[X]/(X^2)$. Write $e$ for the residue class of $X$ and $I=(e)$. The largest ideal $J$ such that $J^n=I^n$ for all sufficiently large $n$ is $I$ itself. In contrast, the union of the colons $(I^{k+1}:I^k)$ for $k\geq1$ is $R$. The ideal $I$ does not contain a non-zero-divisor.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Quotient ring of a commutative ring by an ideal](../../quotient-ring.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../ideal.md)
- [Non-zero-divisor](../../../../GroupTheory/group-rings/ore-condition-for-group-algebras/is-non-zero-divisor.md)
- [Ratliff–Rush closure of an ideal](closure.md)

## Proof depends on

- [Quotient ring of a commutative ring by an ideal](../../quotient-ring.md)
- [Ideal of a ring](../../ideal.md)
- [Radical of an ideal](../radical-of-ideal.md)

## Expansion

The missing local input is the description of the elements and nilpotent ideals of the square-zero polynomial quotient.

## Related results

- [Sum, intersection and product of two ideals](https://github.com/facebookresearch/atlas-lean/blob/663630daf529d73a9d8a8100d07ef7235c8b87e4/graph/roadmap/RingTheory/commutative-rings/operations-on-ideals/sum-intersection-product-of-ideals.md)
- [Colon of two ideals](https://github.com/facebookresearch/atlas-lean/blob/663630daf529d73a9d8a8100d07ef7235c8b87e4/graph/roadmap/RingTheory/commutative-rings/operations-on-ideals/colon-ideal.md)

## Sources

- Maria Evelina Rossi and Irena Swanson, [*Notes on the behavior of the Ratliff-Rush filtration*](https://arxiv.org/pdf/math/0209308v1), arXiv:math/0209308v1 (2002), introduction, p. 1, the square-zero example immediately following the largest-ideal statement.
