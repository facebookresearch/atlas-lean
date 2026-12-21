# Decomposition of a real $L^p$ functional into bounded positive functionals

Let $E=L^p(\mathbb R^n,\mu;\mathbb R)$ for a positive Radon measure $\mu$ and $1\le p<\infty$. Let $L:E\to\mathbb R$ be bounded and real linear. For $u\ge0$ let $P(u)$ and $N(u)$ be respectively the supremum of $L(g)$ and the negative of its infimum as $g$ runs through $E$ with $0\le g\le u$, using the almost-everywhere order.

For arbitrary $f\in E$, write $f^+=\max(f,0)$ and $f^-=\max(-f,0)$. The formulas

$$
 L^+(f)=P(f^+)-P(f^-),\qquad L^-(f)=N(f^+)-N(f^-)
$$

define bounded real linear functionals on all of $E$. Both are positive: each takes a nonnegative value on every class that is nonnegative $\mu$-almost everywhere. Their difference is $L$.

## Depends on

- [The space $L^p$ of a measure](../normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Regular measure](../../measures/regular-measures/radon-measures/regular.md)
- [Continuous dual of a topological module](../../../Topology/topological-modules/dual-space.md)
- [Least upper bound of a subset](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md)

## Proof depends on

- [Order-interval bounds and additivity for a real $L^p$ functional](order-intervals-for-a-real-lp-functional.md): supplies addition, nonnegative homogeneity and bounds for the cone maps, and their difference there.

## Expansion

Attach the extension argument from differences of nonnegative classes to signed classes in the final step of Kinnunen’s Theorem 5.2, p. 122.

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026, [§5.1, Theorem 5.2, p. 115](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=118) (hypotheses and positivity); [proof, step (11), pp. 120–122](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=123), particularly [p. 122, extension by the positive and negative parts of the input](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=125).

## Related topics

- [Construction of positive and negative Jordan parts](../../../Analysis/function-spaces/compact-riesz-representations/real-dual-jordan-2.md)
