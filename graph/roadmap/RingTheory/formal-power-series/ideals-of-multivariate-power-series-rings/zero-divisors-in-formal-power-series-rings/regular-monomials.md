# When a monomial is a two-sided non-zero-divisor

Let $R$ be a unital semiring, not necessarily commutative, and $I$ any set. Write $A=R[[X_i:i\in I]]$ for formal series in commuting central indeterminates, with a coefficient for each finitely supported exponent vector $I\to\mathbb N$. Call an element $u$ a two-sided non-zero-divisor if both $ux=0$ and $xu=0$, considered separately, force $x=0$. For any finitely supported $\alpha:I\to\mathbb N$ and any $a\in R$,

$$aX^\alpha\text{ is a two-sided non-zero-divisor in }A
\quad\Longleftrightarrow\quad a\text{ is a two-sided non-zero-divisor in }R.$$

The criterion tests the coefficient of the monomial, which is its constant coefficient only when $\alpha=0$ (or when the monomial vanishes).

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.monomial_mem_nonZeroDivisors](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/NoZeroDivisors.lean#L135 "MvPowerSeries.monomial_mem_nonZeroDivisors").
