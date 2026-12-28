# Powers of constant polynomials

Let $R$ be a semiring with identity, not necessarily commutative, and let $C:R\to R[T]$ be the [constant polynomial map](constant-polynomial-map.md). For every $a\in R$ and every integer $n\ge 0$,

$$C(a^n)=C(a)^n.$$

The exponent $0$ is included even for $a=0$, and $R$ may have $1=0$.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/Algebra/Polynomial/Basic.lean`: [semiring and index conventions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Basic.lean#L101-L105) and [Polynomial.C_pow](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Basic.lean#L386-L387).
