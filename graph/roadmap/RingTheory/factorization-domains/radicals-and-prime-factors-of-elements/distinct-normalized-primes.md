# The set of distinct normalized prime factors

Let $M$ be a commutative monoid with zero, cancellation by nonzero elements, unique factorization and a fixed normalization of associates. For $a\in M$, its **set of prime factors** is obtained from the multiset of normalized irreducible factors of $a$ by forgetting repetitions. Thus a factor occurring several times contributes one element, in the chosen normalization. For zero and for units the set is empty.

## Sources

- Jineon Baek and Seewoo Lee, [*Formalizing Mason–Stothers Theorem and its Corollaries in Lean 4*](https://arxiv.org/pdf/2408.15180v1), arXiv:2408.15180v1 (2024), §4.2, pp. 5–6, normalized factors, passage from a multiset to a set and the empty-set convention in footnote 4.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [UniqueFactorizationMonoid.primeFactors](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Radical/Basic.lean#L51 "UniqueFactorizationMonoid.primeFactors").
