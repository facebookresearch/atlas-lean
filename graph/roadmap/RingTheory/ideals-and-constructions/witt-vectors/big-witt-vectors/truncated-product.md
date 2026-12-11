# A series quotient for a divisor-closed Witt truncation

Let $A$ be a commutative ring with identity and $S$ a divisor-closed set of positive integers. In the multiplicative group $\Gamma(A)=1+tA[[t]]$, let $I_S(A)$ be the subgroup consisting of the series

$$\prod_{n\in\mathbb Z_{>0}\setminus S}(1-b_nt^n)^{-1},\qquad b_n\in A.$$

The Euler-product map on full Witt vectors induces an isomorphism of abelian groups from $W_S(A)$, with its Witt addition, to $\Gamma(A)/I_S(A)$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Restriction of big Witt vectors to fewer indices](restriction.md)
- [Big Witt addition as multiplication of formal power series](euler-product.md)
- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md)
- [Quotient group by a normal subgroup](../../../../GroupTheory/group-basics/quotient-group.md)
- [Isomorphism of groups](../../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)

## Proof depends on

- [Restriction of big Witt vectors to fewer indices](restriction.md)
- [Big Witt addition as multiplication of formal power series](euler-product.md)
- [Kernel of a homomorphism from a group](../../../../GroupTheory/group-basics/group-homomorphism-kernel.md)
- [First isomorphism theorem for groups](../../../../GroupTheory/group-basics/first-isomorphism-groups.md)

## Expansion

The missing local prerequisite for the quotient argument is the definition of a big Witt ring on a truncation set.

## Related results

- [The big Witt ring determined by its ghost polynomials](https://github.com/facebookresearch/atlas-lean/blob/671d2a87932e902d49d399a99905116451732395/graph/roadmap/RingTheory/ideals-and-constructions/witt-vectors/binomial-rings-and-integer-valued-polynomials/big-witt-ring-and-ghost-components.md)

## Sources

- Lars Hesselholt, [*The big de Rham-Witt complex*](https://arxiv.org/pdf/1006.3125v1), arXiv:1006.3125v1 (2010), §1, Addendum 1.15 with its proof, p. 13.
