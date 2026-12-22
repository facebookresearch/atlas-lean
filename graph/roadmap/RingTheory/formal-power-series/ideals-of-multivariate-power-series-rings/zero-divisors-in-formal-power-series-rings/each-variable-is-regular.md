# Multiplication by an indeterminate detects zero on either side

Let $R$ be a unital semiring, not necessarily commutative, and $I$ any set. Write $A=R[[X_i:i\in I]]$ for formal series in commuting central indeterminates, with a coefficient for each finitely supported exponent vector $I\to\mathbb N$. Fix $i\in I$. The series $X_i$, with coefficient $1_R$ at the exponent of that variable and zero elsewhere, is a two-sided non-zero-divisor. Explicitly, for every $G\in A$,

$$X_iG=0\ \Longrightarrow\ G=0,\qquad GX_i=0\ \Longrightarrow\ G=0.$$

The coefficient semiring itself is not assumed to have no zero divisors.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.X_mem_nonZeroDivisors](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/NoZeroDivisors.lean#L142 "MvPowerSeries.X_mem_nonZeroDivisors").
