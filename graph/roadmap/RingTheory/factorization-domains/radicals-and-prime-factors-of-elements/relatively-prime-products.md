# The radical of a product of relatively prime elements

Let $M$ be a commutative monoid with zero, cancellation by nonzero elements, unique factorization and a fixed normalization of associates. Suppose $a,b\in M$ are relatively prime in the divisibility sense: each common divisor of $a$ and $b$ is a unit. Then

$$\operatorname{rad}(ab)=\operatorname{rad}(a)\operatorname{rad}(b).$$

No addition or linear combination equal to one is part of the hypothesis. Neither factor is separately required to be nonzero.

## Sources

- Greg Martin and Winnie Miao, [*abc Triples*](https://arxiv.org/pdf/1409.2974v1), arXiv:1409.2974v1 (2014), §1, p. 1, for multiplicativity on relatively prime positive integers.
- Jineon Baek and Seewoo Lee, [*Formalizing Mason–Stothers Theorem and its Corollaries in Lean 4*](https://arxiv.org/pdf/2408.15180v1), arXiv:2408.15180v1 (2024), §4.2, pp. 6–7, for the coprime ring case. The pinned monoid theorem uses the common-divisor condition rather than a Bézout identity.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [UniqueFactorizationMonoid.radical_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Radical/Basic.lean#L317 "UniqueFactorizationMonoid.radical_mul").
