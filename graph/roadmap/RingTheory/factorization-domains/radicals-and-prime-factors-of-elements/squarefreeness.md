# The radical has no nonunit square divisor

Let $M$ be a commutative monoid with zero, cancellation by nonzero elements, unique factorization and a fixed normalization of associates. For every $a\in M$, the element $\operatorname{rad}(a)$ is squarefree: for every $x\in M$,

$$x^2\mid\operatorname{rad}(a)\quad\Longrightarrow\quad x\text{ is a unit}.$$

The implication concerns squares of arbitrary elements, not just squares of normalized primes.

## Sources

- Noah Lebowitz-Lockard, [*On pairs of consecutive sequences with the same radicals*](https://arxiv.org/pdf/2507.09899v1), arXiv:2507.09899v1 (2025), §1, p. 1, for the radical as the largest squarefree divisor of a positive integer.
- Jineon Baek and Seewoo Lee, [*Formalizing Mason–Stothers Theorem and its Corollaries in Lean 4*](https://arxiv.org/pdf/2408.15180v1), arXiv:2408.15180v1 (2024), §4.2, p. 6, for the monoid product without repeated factors. The implication for arbitrary square divisors is the pinned statement.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [UniqueFactorizationMonoid.squarefree_radical](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Radical/Basic.lean#L232 "UniqueFactorizationMonoid.squarefree_radical").
