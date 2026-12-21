# Detecting zero products with the series on the right

Let $R$ be a unital semiring, not necessarily commutative, and $I$ any set. Write $A=R[[X_i:i\in I]]$ for formal series in commuting central indeterminates, with a coefficient for each finitely supported exponent vector $I\to\mathbb N$. Let $F\in A$ have constant coefficient $a$. If $ra=0$ forces $r=0$ for every $r\in R$, then for every $G\in A$,

$$GF=0\quad\Longrightarrow\quad G=0.$$

Here the hypothesis and conclusion put $a$ and $F$, respectively, on the right. This is a sufficient test using the constant coefficient, not a characterization of all such series.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.mem_nonZeroDivisorsRight_of_constantCoeff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/NoZeroDivisors.lean#L55 "MvPowerSeries.mem_nonZeroDivisorsRight_of_constantCoeff").
