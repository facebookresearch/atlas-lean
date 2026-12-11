# The weighted order of a product is the sum of the weighted orders

Let $R$ be a unital semiring, not necessarily commutative, and $I$ any set. Write $A=R[[X_i:i\in I]]$ for formal series in commuting central indeterminates, with a coefficient for each finitely supported exponent vector $I\to\mathbb N$. Suppose a product in $R$ can be zero only if one factor is zero. Give each variable $i\in I$ a weight $w(i)\in\mathbb N$, possibly zero. For $f\ne0$, its weighted order $v_w(f)$ is the smallest $\sum_i\alpha_i w(i)$ among the monomials $X^\alpha$ with nonzero coefficient in $f$; each exponent vector $\alpha$ has finite support. Set $v_w(0)=\infty$, with infinity absorbing for addition. Then for all $F,G\in A$,

$$v_w(FG)=v_w(F)+v_w(G).$$

The two factors need not be nonzero, and multiplication in $R$ need not be commutative.

## Related results

- [Order of a product of formal power series](https://github.com/facebookresearch/atlas-lean/blob/1e226caaf4e57868f713c3b315f0be98abde7ceb/graph/roadmap/RingTheory/formal-power-series/units-order-and-completion/order-of-a-product.md)

## Sources

- B. Sambale, [*An invitation to formal power series*](https://arxiv.org/pdf/2205.00879v7), arXiv:2205.00879v7 (1 August 2026), Definition 2.1(ii) and the proof of Lemma 2.2, pp. 3–4, for the ordinary least exponent of a product in one variable over a field (with the domain extension noted after the proof). The arbitrary nonnegative weights and semiring setting are not asserted there.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.weightedOrder_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/NoZeroDivisors.lean#L158 "MvPowerSeries.weightedOrder_mul").
