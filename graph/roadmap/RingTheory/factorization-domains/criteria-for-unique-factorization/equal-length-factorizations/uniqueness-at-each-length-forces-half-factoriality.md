# Uniqueness at each length forces half-factoriality in an atomic domain

Let $R$ be a commutative integral domain. A factorization of a nonzero nonunit $a$ is an expression for $a$ as a finite product of irreducibles; its **length** counts the factors with multiplicity. The domain is **atomic** if every such $a$ has a factorization. Two irreducibles are **associates** when one is a unit multiple of the other. Two factorizations are equivalent when their lists of factors can be paired bijectively so that the paired factors are associates.

For an atomic domain, distinguish these two conditions:

- **Uniqueness at each length (OHFD).** Fix any nonzero nonunit $a$ and any positive integer $n$. Among the factorizations of $a$ of length $n$ there is at most one equivalence class. This hypothesis makes no comparison between different lengths.
- **Half-factoriality (HFD).** For each nonzero nonunit $a$, the lengths of all its factorizations agree. This condition by itself does not require the factors to match.

**Coykendall–Smith, Theorem 2.10.** If an atomic integral domain has uniqueness at each length, then it is half-factorial: given $a=p_1\cdots p_r=q_1\cdots q_s$ with $a$ a nonzero nonunit and all the displayed factors irreducible, one has $r=s$ without assuming this equality.

## Depends on

- [Association by a unit](../../../../Algebra/divisibility-and-gcd/association-by-a-unit/statement.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md): $R$ is commutative with identity, so factorizations are compared up to reordering.
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../../Algebra/rings-and-fields/domain.md) supplies cancellation; here the multiplication is commutative and the ring has an identity.
- [Irreducible elements in a monoid](../../../../Algebra/divisibility-and-gcd/irreducible-elements.md) gives the factor condition: if an irreducible is written as a product of two elements, at least one of the two is a unit.

## Proof depends on

- After common associate factors have been cancelled, Proposition 2.3 matches the long-side classes and the short-side classes separately across two unequal-length relations, and Proposition 2.4 excludes a nonprime irreducible from playing both roles under the assumption of an OHFD that is not half-factorial.
- Corollary 2.5 makes the set of classes on each side finite and shows that every unequal-length relation contains representatives of all the required classes on the corresponding side.
- Definition 2.7 singles out a master relation by fixing one long irreducible and choosing its multiplicity as small as possible among the reduced relations.
- Proposition 2.9 shows that, up to associates and interchanging the sides, every unequal-length relation left after cancellation is a positive integral power of the master relation.
- The proof of Theorem 2.10 uses differences in the [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md) to rule out each possible arrangement of that relation; cancellation in a monoid alone is not this argument.

## Expansion

Separate the matching condition from the equality of lengths, reduce a putative unequal-length pair by cancellation, and carry out the ring argument excluding the resulting relation.

## Related results

- [Unique factorization tested by products of primes](../prime-factor-test.md) characterizes unique factorization through the existence of prime factors rather than the comparison of lengths of irreducible factorizations.

## Sources

- Jim Coykendall and William W. Smith, *On unique factorization domains*, *Journal of Algebra* **332** (2011), 62–70. DOI: `10.1016/j.jalgebra.2010.10.024`. Locators are printed journal pages in the [UNC Carolina Digital Repository copy](https://cdr.lib.unc.edu/downloads/5h73q453t): Definitions 1.1–1.2, pp. 62–63; Definitions 2.1–2.2 and Propositions 2.3–2.4, p. 64; Corollary 2.5, p. 65; Definition 2.7 and Proposition 2.9, pp. 66–67; Theorem 2.10 and proof, pp. 67–69.
