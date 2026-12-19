# The radical divides the original element

Let $M$ be a commutative monoid with zero, cancellation by nonzero elements, unique factorization and a fixed normalization of associates. For every $a\in M$ one has

$$\operatorname{rad}(a)\mid a.$$

This means that some $c\in M$ satisfies $a=\operatorname{rad}(a)c$. There is no nonzero or nonunit hypothesis on $a$.

## Sources

- Jineon Baek and Seewoo Lee, [*Formalizing Mason–Stothers Theorem and its Corollaries in Lean 4*](https://arxiv.org/pdf/2408.15180v1), arXiv:2408.15180v1 (2024), §4.2, p. 6, the divisibility assertion after the positive-power formula.
- Noah Lebowitz-Lockard, [*On pairs of consecutive sequences with the same radicals*](https://arxiv.org/pdf/2507.09899v1), arXiv:2507.09899v1 (2025), §1, p. 1, for the radical as a divisor of a positive integer.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [UniqueFactorizationMonoid.radical_dvd_self](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Radical/Basic.lean#L177 "UniqueFactorizationMonoid.radical_dvd_self").
