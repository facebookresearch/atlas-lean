# When a one-dimensional domain of finite character is Jacobson

Let $R$ be a commutative integral domain with identity and Krull dimension exactly one. Write $\operatorname{Max}(R)$ for the set of its maximal ideals. Assume that $R$ has **finite character**: for each $x\in R$ with $x\ne 0$, the set of maximal ideals containing $x$ is finite.

Then

$$R\text{ is Jacobson}\quad\Longleftrightarrow\quad\operatorname{Max}(R)\text{ is infinite}.$$

Here the Jacobson condition means that each prime ideal of $R$ is the intersection of the maximal ideals containing it. Finite character is a condition on each individual nonzero element, not a finiteness condition on the set of all maximal ideals. No Noetherian hypothesis is required.

## Depends on

- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../Algebra/rings-and-fields/domain.md), in the commutative case.
- [Ideal of a ring](../ideal.md)
- [An ideal of a commutative ring with identity is maximal iff the quotient is a field](../maximal-ideal-field.md), for maximal ideals.
- [Krull dimension of a commutative semiring](../../local-rings/krull-dimension/krull-dimension.md), for the length of a chain of prime ideals.
- [Finite set](../../../SetTheory/finite-sets/finite-set.md), applied separately to each set of maximal ideals containing a given nonzero element.

## Proof depends on

- [Krull dimension of a commutative semiring](../../local-rings/krull-dimension/krull-dimension.md), for the fact that a nonzero prime in this domain must be maximal.
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../Algebra/rings-and-fields/domain.md), for nonvanishing of a product of finitely many nonzero elements.
- [Ideal of a ring](../ideal.md), for membership of a product in each ideal containing one of its factors.
- [Units characterization of the Jacobson radical of a commutative ring](../jacobson-radical-unit-characterization.md), for its description as the intersection of all maximal ideals.

## Expansion

Supply the prime-intersection criterion from (15.20) and the two intersection tests used in Lemma (15.21): nonvanishing for a finite family of nonzero maximal ideals in a domain, and vanishing for the whole infinite family under the finite-character hypothesis.

## Related results

- [Testing a Jacobson ring on prime ideals](https://github.com/facebookresearch/atlas-lean/blob/ae2c59df233bef82f4fc7e30081be64498c567be/graph/roadmap/RingTheory/commutative-rings/jacobson-rings/prime-intersection-criterion.md), the criterion used for the zero prime and the nonzero primes.
- [The integers and a Jacobson criterion for Noetherian domains](https://github.com/facebookresearch/atlas-lean/blob/ae2c59df233bef82f4fc7e30081be64498c567be/graph/roadmap/RingTheory/commutative-rings/jacobson-rings/integers-and-noetherian-domains.md), for a sufficient condition assuming Noetherianity.
- [The pseudo-radical in dimension one](https://github.com/facebookresearch/atlas-lean/blob/5de2f9dabffb9cc9a1cb50bfb8d683aeb208a5f3/graph/roadmap/RingTheory/commutative-rings/jacobson-rings/goldman-domains-and-the-pseudo-radical/dimension-one.md), which identifies the intersection of the nonzero prime ideals with the Jacobson radical.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Lemma (15.21) and its proof, printed p. 93; (15.20) on the same page gives the prime-intersection criterion.
