# Restriction of big Witt vectors to fewer indices

Let $T\subseteq S$ be sets of positive integers closed under positive divisors, and let $A$ be a commutative ring with identity. Write $W_S(A)$ for the big Witt ring indexed by $S$. Forgetting the Witt coordinates with indices outside $T$ defines a ring homomorphism

$$R_T^S:W_S(A)\longrightarrow W_T(A),\qquad (a_s)_{s\in S}\longmapsto(a_t)_{t\in T}.$$

This homomorphism is natural in the coefficient ring $A$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Functor](../../../../CategoryTheory/categories-and-functors/functor.md)
- [Natural transformation](../../../../CategoryTheory/categories-and-functors/natural-transformation.md)

## Proof depends on

- [Functor](../../../../CategoryTheory/categories-and-functors/functor.md)
- [Natural transformation](../../../../CategoryTheory/categories-and-functors/natural-transformation.md)

## Expansion

The construction of the big Witt ring on a divisor-closed set is not yet a local prerequisite.

## Related results

- [The big Witt ring determined by its ghost polynomials](https://github.com/facebookresearch/atlas-lean/blob/671d2a87932e902d49d399a99905116451732395/graph/roadmap/RingTheory/ideals-and-constructions/witt-vectors/binomial-rings-and-integer-valued-polynomials/big-witt-ring-and-ghost-components.md)

## Sources

- Lars Hesselholt, [*The big de Rham-Witt complex*](https://arxiv.org/pdf/1006.3125v1), arXiv:1006.3125v1 (2010), §1, paragraph after Proposition 1.2, p. 6; the indexing convention is on p. 5.
