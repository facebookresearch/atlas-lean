# Products of commuting idempotents are idempotent

In a semigroup $S$, let $a,b\in S$ satisfy $ab=ba$, $aa=a$ and $bb=b$. Then $ab$ is also idempotent: $(ab)(ab)=ab$.

## Idea

Each factor is unchanged by multiplying it by itself. The product statement asks for those two factors to commute, not for the entire semigroup to be commutative.

Sources:

- [Mathlib, `IsIdempotentElem.mul_of_commute`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Idempotent.lean#L55 "IsIdempotentElem.mul_of_commute").
- [Mathlib, `IsIdempotentElem.zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Idempotent.lean#L25 "IsIdempotentElem.zero").
- [Mathlib, `Commute.zero_right`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Commute.lean#L60 "Commute.zero_right").

## Statements

- [A product of commuting idempotents](a-product-of-commuting-idempotents.md)
- [The absorbing zero is idempotent](the-absorbing-zero-is-idempotent.md) — In a semigroup with zero this supplies an idempotent factor that commutes with every element, so the product theorem applies to it and any other idempotent.
