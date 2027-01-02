# Area bound and equality for temperature drops

Let $n\ge 2$ be an integer and $m_i,b_i > 0$ for $1\le i\le n$. For $D > \sum_{i=1}^n m_i$, let $c > 0$ be the scale for which the drops $d_i^*=\max\{m_i,c b_i\}$ sum to $D$.

Every real vector $d$ with $d_i\ge m_i$ and $\sum_{i=1}^n d_i=D$ satisfies

$$
\sum_{i=1}^n\frac{b_i^2}{d_i}
\ge \sum_{i=1}^n\frac{b_i^2}{d_i^*}.
$$

Equality holds if and only if $d_i=d_i^*$ for every $i$.

## Depends on

- [Existence of a scale for temperature drops subject to minima](exists-scale-for-minimum-temperature-drops.md)
- [Uniqueness of the scale for temperature drops subject to minima](unique-scale-for-minimum-temperature-drops.md)

## Proof depends on

- [Weighted span with binding temperature drops](weighted-span-with-binding-temperature-drops.md)
- [Sedrakyan's inequality for finite sums](../../../Algebra/big-operators/inequalities-for-finite-sums-and-products-in-ord/sedrakyan-inequality-for-finite-sums.md)
- [Weighted Cauchy Schwarz Equality](../../../Algebra/not-yet-classified/sq-sum-abs-le-sum-sq-div-and-eq-iff.md)

## Expansion

Check the bound with numerators $b_i w_i$ and denominators $w_i^2d_i$, where $w_i=b_i/d_i^*$. For the equality case, verify the hypotheses for weights $w_i^2d_i/\sum_j b_jw_j$ and identify every drop, including those at a binding minimum.

## Sources

Derived here from the weighted span bound and the finite-sum inequalities.
