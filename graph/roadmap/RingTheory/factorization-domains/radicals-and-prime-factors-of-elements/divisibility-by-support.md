# Radical divisibility is inclusion of normalized prime supports

Let $M$ be a commutative monoid with zero, cancellation by nonzero elements, unique factorization and a fixed normalization of associates. Let $a,b\in M$ and let $P(a),P(b)$ be their sets of normalized prime factors, with repetitions discarded. Then

$$\operatorname{rad}(a)\mid\operatorname{rad}(b)\quad\Longleftrightarrow\quad P(a)\subseteq P(b).$$

The right-hand side compares sets, not multiplicities. The factor set of zero is taken to be empty, and neither argument is assumed nonzero.

## Sources

- Jineon Baek and Seewoo Lee, [*Formalizing Mason–Stothers Theorem and its Corollaries in Lean 4*](https://arxiv.org/pdf/2408.15180v1), arXiv:2408.15180v1 (2024), §4.2, p. 7, for preservation of the prime divisors of a nonzero element on passage to its radical; p. 6, footnote 4, for the convention at zero. The full two-argument inclusion criterion is the pinned statement.
- Greg Martin and Winnie Miao, [*abc Triples*](https://arxiv.org/pdf/1409.2974v1), arXiv:1409.2974v1 (2014), §1, p. 1, for the distinct-prime description on positive integers.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [UniqueFactorizationMonoid.radical_dvd_radical_iff_primeFactors_subset_primeFactors](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Radical/Basic.lean#L270 "UniqueFactorizationMonoid.radical_dvd_radical_iff_primeFactors_subset_primeFactors").
