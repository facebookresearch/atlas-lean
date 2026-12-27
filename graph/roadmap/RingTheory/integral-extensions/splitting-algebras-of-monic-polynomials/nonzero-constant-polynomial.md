# When a constant polynomial is nonzero

Let $R$ be a semiring with identity, not necessarily commutative, and let $C:R\to R[T]$ be the [constant polynomial map](constant-polynomial-map.md). For each $a\in R$,

$$C(a)\ne 0\text{ in }R[T]\quad\Longleftrightarrow\quad a\ne 0\text{ in }R.$$

The statement allows $1=0$ in $R$.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/Algebra/Polynomial/Basic.lean`: [semiring conventions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Basic.lean#L101-L105) and [Polynomial.C_ne_zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Basic.lean#L585-L586).
