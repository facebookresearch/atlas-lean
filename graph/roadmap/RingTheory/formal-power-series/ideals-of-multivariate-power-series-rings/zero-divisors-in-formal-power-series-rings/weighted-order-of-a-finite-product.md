# Weighted order is additive over a finite product of series

Let $R$ be a nontrivial commutative semiring with identity and no zero divisors. Let $I$ be any set and $A=R[[X_i:i\in I]]$ the multivariate formal series semiring. Give each variable $i\in I$ a weight $w(i)\in\mathbb N$, possibly zero. For $f\ne0$, its weighted order $v_w(f)$ is the smallest $\sum_i\alpha_i w(i)$ among the monomials $X^\alpha$ with nonzero coefficient in $f$; each exponent vector $\alpha$ has finite support. Set $v_w(0)=\infty$, with infinity absorbing for addition. Given any index set $J$, a finite subset $S\subseteq J$ and a family $F_j\in A$ indexed by $J$,

$$v_w\!\left(\prod_{j\in S}F_j\right)=\sum_{j\in S}v_w(F_j).$$

For the empty subset this gives $v_w(1_A)=0$. The coefficient semiring is commutative and $1_R\ne0_R$ in this finite-family statement.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.weightedOrder_prod](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/NoZeroDivisors.lean#L188 "MvPowerSeries.weightedOrder_prod").
