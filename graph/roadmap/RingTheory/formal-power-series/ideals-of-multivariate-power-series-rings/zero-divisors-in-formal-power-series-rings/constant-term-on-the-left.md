# Detecting zero products with the series on the left

Let $R$ be a unital semiring, not necessarily commutative, and $I$ any set. Write $A=R[[X_i:i\in I]]$ for formal series in commuting central indeterminates, with a coefficient for each finitely supported exponent vector $I\to\mathbb N$. Let $F\in A$ have constant coefficient $a$. Suppose $ar=0$ implies $r=0$ for every $r\in R$. Then for every $G\in A$,

$$FG=0\quad\Longrightarrow\quad G=0.$$

The order of the factors is part of the assertion: both the coefficient $a$ and the series $F$ multiply on the left. The hypothesis does not require $a$ to be a unit.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.mem_nonZeroDivisorsLeft_of_constantCoeff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/NoZeroDivisors.lean#L76 "MvPowerSeries.mem_nonZeroDivisorsLeft_of_constantCoeff").
