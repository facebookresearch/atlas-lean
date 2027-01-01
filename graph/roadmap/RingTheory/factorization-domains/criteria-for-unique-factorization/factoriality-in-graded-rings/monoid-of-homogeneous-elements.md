# The monoid of homogeneous elements of a graded ring

Let $K$ be an abelian group, written additively, and let $R=\bigoplus_{w\in K}R_w$ be a commutative ring with $1\ne0$ that is graded by $K$, so $R_vR_w\subseteq R_{v+w}$. Suppose that the product of two nonzero homogeneous elements is never $0$. Let $H(R)=\bigcup_wR_w$ be the set of the homogeneous elements, with $0$.

1. $1\in R_0$, and $H(R)$ is a commutative monoid with zero under multiplication, in which nonzero factors can be cancelled.
2. If a homogeneous element is a unit of $R$, then its inverse is homogeneous. If $g\ne0$ and $h$ are homogeneous and $g$ divides $h$ in $R$, then $h=gx$ with a homogeneous $x$, which has the degree $\deg h-\deg g$ if $h\ne0$. So $H(R)$ has the same units among the homogeneous elements and the same divisibility between them as $R$.
3. A nonzero homogeneous nonunit $p$ is called *$K$-prime* if for homogeneous $g,h$ with $p\mid gh$ always $p\mid g$ or $p\mid h$, that is, if $p$ is a prime element of the monoid $H(R)$. The ring $R$ is called *factorially $K$-graded* if every nonzero homogeneous nonunit is a product of $K$-primes. This holds if and only if $H(R)$ is a monoid with unique factorization.

For the trivial group $K=0$ this is the multiplicative monoid of an integral domain, and factorially graded means that the domain has unique factorization.

## Depends on

- [Commutative ring with identity](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md)
- [Internal direct sum decompositions](../../../../Algebra/graded-structures/internal-direct-sum-decompositions/statement.md), for the components of an element
- [Prime elements in a commutative monoid with zero](../../../../Algebra/divisibility-and-gcd/prime-elements.md)
- [Unit](../../../../GroupTheory/semigroups-and-monoids/ring-unit.md)

## Proof depends on

- [Unique factorization tested by products of primes](../prime-factor-test.md), for item 3

## Expansion

The proof compares components of the same degree. A source check compares the definitions with the standing conventions of the cited article.

## Sources

- Benjamin Bechtold, *Factorially graded rings and Cox rings*, *Journal of Algebra* **369** (2012), 351–359. DOI: `10.1016/j.jalgebra.2012.07.030`. Locators for [arXiv:1201.3773v1](https://arxiv.org/pdf/1201.3773v1): standing conventions and definitions, p. 1.

The formulation with a monoid and its proof are derived here.
