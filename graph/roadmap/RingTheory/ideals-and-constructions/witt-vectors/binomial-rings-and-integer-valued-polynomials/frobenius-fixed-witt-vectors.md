# The simultaneous Frobenius fixed ring is right adjoint to binomial-ring inclusion

For any commutative ring $A$ with identity, take the simultaneous fixed subring of its untruncated big Witt ring,

$$
C(A)=\{w\in W(A):F_n(w)=w\text{ for every }n\geq1\}.
$$

This gives a functor to commutative binomial rings, right adjoint to the inclusion $U$ into commutative rings with identity. Thus for any commutative binomial ring $B$ there is a bijection, natural in both $B$ and $A$,

$$
\operatorname{Hom}_{\rm Ring}(U(B),A)\simeq\operatorname{Hom}_{\rm BinRing}(B,C(A)).
$$

## Depends on

- [The big Witt ring determined by its ghost polynomials](big-witt-ring-and-ghost-components.md)
- [Frobenius maps shift the big Witt ghost indices](frobenius-maps-for-big-witt-vectors.md)
- [Binomial structure from rising factorials](binomial-structure.md)
- [Unital homomorphisms preserve binomial coefficients](homomorphisms-preserve-binomial-operations.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Subring containing the identity](../../../../Algebra/rings-and-fields/subring-with-identity.md)
- [Adjunction between functors](../../../../CategoryTheory/adjunctions-and-kan-extensions/adjunction.md)

## Proof depends on

- [The big Witt ring determined by its ghost polynomials](big-witt-ring-and-ghost-components.md)
- [Frobenius maps shift the big Witt ghost indices](frobenius-maps-for-big-witt-vectors.md)
- [Unital homomorphisms preserve binomial coefficients](homomorphisms-preserve-binomial-operations.md)
- [Adjunction between functors](../../../../CategoryTheory/adjunctions-and-kan-extensions/adjunction.md)

## Expansion

The missing identification is between the common Witt Frobenius fixed points and the elements fixed by all Adams operations in the universal lambda ring; the construction of the binomial right adjoint is recorded in Elliott, §2, Theorem 2.1, p. 3, and Horel, §1, p. 3.

## Sources

- G. Horel, [*Binomial rings and homotopy theory*](https://arxiv.org/pdf/2211.02349v1), arXiv:2211.02349v1, §1, p. 3, the description of the right adjoint by the fixed points of all big Witt Frobenius operations.
- J. Elliott, [*Idempotent plethories*](https://arxiv.org/pdf/1505.06493v1), arXiv:1505.06493v1, §2, Theorem 2.1 and the preceding description via the universal lambda ring, p. 3, for the right adjunction.
