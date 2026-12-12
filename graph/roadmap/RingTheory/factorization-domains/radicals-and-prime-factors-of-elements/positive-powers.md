# Positive powers preserve the radical

Let $M$ be a commutative monoid with zero, cancellation by nonzero elements, unique factorization and a fixed normalization of associates. If $a\in M$ and $n$ is a positive integer, then

$$\operatorname{rad}(a^n)=\operatorname{rad}(a).$$

The exponent is required to be nonzero; the element $a$ is not.

## Sources

- Jineon Baek and Seewoo Lee, [*Formalizing Mason–Stothers Theorem and its Corollaries in Lean 4*](https://arxiv.org/pdf/2408.15180v1), arXiv:2408.15180v1 (2024), §4.2, p. 6, the power law in the multiplicative monoid setting.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [UniqueFactorizationMonoid.radical_pow](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Radical/Basic.lean#L169 "UniqueFactorizationMonoid.radical_pow").
