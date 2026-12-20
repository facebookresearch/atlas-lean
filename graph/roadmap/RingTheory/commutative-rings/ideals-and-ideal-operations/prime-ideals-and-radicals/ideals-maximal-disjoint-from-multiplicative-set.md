# Ideals maximal among those disjoint from a multiplicative subset are prime

Let $R$ be a commutative ring with identity, $S \subseteq R$ a multiplicative subset, meaning that $1 \in S$ and $xy \in S$ whenever $x, y \in S$, and $\mathfrak a$ an ideal of $R$ with $\mathfrak a \cap S = \emptyset$. Let $\Sigma$ be the set of ideals $\mathfrak b$ of $R$ with $\mathfrak a \subseteq \mathfrak b$ and $\mathfrak b \cap S = \emptyset$, ordered by inclusion. Then $\Sigma$ has a maximal element, and every maximal element of $\Sigma$ is a prime ideal of $R$.

## Depends on

- [Prime ideal of a commutative ring](prime-ideal.md)
- [Ideal of a ring](../ideal.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Partially ordered set](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md)

## Proof depends on

- [Zorn's lemma](../../../../Order/ordered-sets/chains-directed-sets-and-maximality/zorns-lemma.md)

## Remarks

- Mathlib proves, for commutative semirings and a submonoid $S$, that an ideal disjoint from $S$ every strictly larger ideal of which meets $S$ is prime, [Ideal.isPrime_of_maximally_disjoint](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Maximal.lean#L185 "Ideal.isPrime_of_maximally_disjoint"), and that an ideal disjoint from $S$ lies in a prime ideal disjoint from $S$, [Ideal.exists_le_prime_disjoint](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Maximal.lean#L209 "Ideal.exists_le_prime_disjoint").

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, Worldwide Center of Mathematics, version of September 1, 2013, https://web.mit.edu/18.705/www/13Ed.pdf, Proposition (3.12), pp. 12–13, with multiplicative subsets as in Definition (2.1), p. 7.
- J. S. Milne, *A Primer of Commutative Algebra*, version 4.03, 2020, https://www.jmilne.org/math/xnotes/CA.pdf, Section 2, Proposition 2.2, p. 5, which states the existence of maximal elements for an arbitrary subset $S$ disjoint from $\mathfrak a$, and their primality when $S$ is multiplicative.
