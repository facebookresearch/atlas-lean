# A prime of a Noetherian ring has height at most r exactly when it is minimal over an ideal with r generators

Let $R$ be a commutative Noetherian ring with identity, let $\mathfrak p$ be a prime ideal of $R$ and let $r \ge 0$ be an integer. Then $\operatorname{ht}(\mathfrak p) \le r$ if and only if there are elements $x_1, \dots, x_r \in R$ such that $\mathfrak p$ is minimal among the prime ideals containing the ideal $(x_1, \dots, x_r)$. Here $\operatorname{ht}$ is the [height](height-of-prime-ideal.md), and for $r = 0$ the ideal $(x_1, \dots, x_r)$ is the zero ideal.

## Depends on

- [Noetherian ring](../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Height of a prime ideal](height-of-prime-ideal.md)
- [Ideal of a ring](../../commutative-rings/ideal.md)

## Proof depends on

- [Dimension theorem for Noetherian local rings](../graduate-commutative-algebra/filtrations-and-hilbert-functions/dimension-theorem.md)
- [The height of a prime ideal of a commutative ring equals the Krull dimension of the localization at it](../height-equals-dimension-localization.md)
- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../ideals-and-constructions/localization-of-ideals-and-submodules/localization-prime-correspondence.md)
- [The radical of an ideal is the intersection of the prime ideals containing it](../../commutative-rings/products-and-powers-of-ideals/radical-intersection-primes.md)

## Remarks

- The implication from right to left is [Krull's height theorem for commutative Noetherian rings](../krull-height-theorem.md).
- Mathlib states the equivalence for every $n \in \{0, 1, 2, \dots\} \cup \{\infty\}$, with an ideal of span rank at most $n$ in place of $r$ generators: [Ideal.height_le_iff_exists_minimalPrimes](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/KrullsHeightTheorem.lean#L323 "Ideal.height_le_iff_exists_minimalPrimes").

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, version of September 1, 2013, author-hosted at https://web.mit.edu/18.705/www/13Ed.pdf, Section 21 (Dimension), Corollary (21.8) and its proof.
