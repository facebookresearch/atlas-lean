# Base change of a formal group law

Let $f\colon R\to S$ be a unital homomorphism of commutative rings and let
$F$ be a [one-dimensional formal group law](formal-group-law.md) over $R$.
Write $c_{ij}$ for the coefficient of $X^iY^j$ in $F(X,Y)$, for nonnegative
integers $i,j$. The **base change** of $F$ along $f$ is the formal group law
over $S$ given by

$$
(f^*F)(X,Y)=\sum_{i,j\ge 0} f(c_{ij})X^iY^j.
$$

## Sources

- Pinned Mathlib: [`FormalGroup.map`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/FormalGroup/Basic.lean#L184-L194) and [`MvPowerSeries.map`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Basic.lean#L512-L513).
