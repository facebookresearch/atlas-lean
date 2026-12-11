# Associated elements have equal radicals

Let $M$ be a commutative monoid with zero, cancellation by nonzero elements, unique factorization and a fixed normalization of associates. If $a,b\in M$ are associated, meaning that $b=au$ for some unit $u$, then

$$\operatorname{rad}(a)=\operatorname{rad}(b).$$

Both radicals use the same normalization. The conclusion is equality of elements, not merely equality up to a unit.

## Sources

- Jineon Baek and Seewoo Lee, [*Formalizing Mason–Stothers Theorem and its Corollaries in Lean 4*](https://arxiv.org/pdf/2408.15180v1), arXiv:2408.15180v1 (2024), §4.2, pp. 5–7, for normalization of associate factors and the stated sign-invariance example. The pinned result concerns any unit relating two elements of the monoid.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [UniqueFactorizationMonoid.radical_eq_of_associated](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Radical/Basic.lean#L148 "UniqueFactorizationMonoid.radical_eq_of_associated").
