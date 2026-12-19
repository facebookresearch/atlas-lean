# Nil-clean matrix rings over a principal ideal domain

Let $R$ be a commutative principal ideal domain with identity, and fix an integer $n\ge 1$. The following are equivalent:

1. For every $A\in M_n(R)$ there exist $E,N\in M_n(R)$ such that $A=E+N$, $E^2=E$, and $N^k=0$ for some integer $k\ge 1$.
2. The ring $R$ is isomorphic to the two-element field $\mathbb F_2$.

The first condition says that $M_n(R)$ is *nil-clean*. It does not require $E$ and $N$ to commute.

## Depends on

- [Principal ideal ring and principal ideal domain](../principal-ideal-ring.md)
- [The Galois field with pⁿ elements](../../../FieldTheory/finite-fields/finite-field-existence.md), with $p=2$ and extension degree one.

## Proof depends on

- [Smith normal form](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/smith-normal-form/smith-normal-form.md), for the diagonal reduction over $R$ in Proposition 2.1 of the source. Lemma 2.3 supplies the separate similarity step for an idempotent.
- [Idempotents in a monoid with zero and left cancellation away from zero](../../../Algebra/rings-and-fields/boolean-rings-basics/idempotents-under-cancellation.md), to conclude that each diagonal entry of the idempotent is $0$ or $1$ in the domain $R$.
- Hadjirezaei and Karimzadeh use Lemma 2.2 to obtain characteristic two in the necessary direction. For sufficiency they invoke the field case in Lemma 2.4.

## Expansion

Formalize Hadjirezaei–Karimzadeh, Theorem 2.6 (pp. 92–95), using the field case for the two-element field and the reduction of the idempotent summand for the converse.

## Related results

- [Euclidean domains and principal ideals](https://github.com/facebookresearch/atlas-lean/blob/aaddc67d9f801e5986dddd3344beaec207a95af6/graph/roadmap/RingTheory/factorization-domains/euclidean-domains/README.md), for the surrounding results about principal ideals; no Euclidean division hypothesis is needed here.

## Sources

- Somayeh Hadjirezaei and Somayeh Karimzadeh, [*Matrix rings over a principal ideal domain in which elements are nil-clean*](https://doi.org/10.13069/jacodesmath.82415), *Journal of Algebra Combinatorics Discrete Structures and Applications* **3** (2016), no. 2, 91–96, Theorem 2.6 (statement p. 92, proof pp. 92–95). Their Lemma 2.4 (p. 92) recalls the field case from S. Breaz, G. Călugăreanu, P. Danchev and T. Micu, *Nil-clean matrix rings*, Theorem 3 ([1] in the paper).
