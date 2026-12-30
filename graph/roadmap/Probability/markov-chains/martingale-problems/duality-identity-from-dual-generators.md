# The duality identity for two martingale problems with dual generators

Let $E$ and $F$ be metric spaces with their Borel $\sigma$-algebras, and let $A$ and $B$ be sets of pairs of bounded measurable functions on $E$ and on $F$. Let $H, G : E \times F \to \mathbb R$ be bounded and measurable for the product $\sigma$-algebra, with

$$
(H(\cdot, y), G(\cdot, y)) \in A \quad \text{for all } y \in F
\qquad \text{and} \qquad
(H(x, \cdot), G(x, \cdot)) \in B \quad \text{for all } x \in E .
$$

Let $\mu$ be a probability measure on $E$ and $y \in F$. Let $X$ be a solution of the $(A, \mu)$ [martingale problem](martingale-problems-generic-definition.md) and $Y$ a solution of the $(B, \delta_y)$ martingale problem with respect to a probability measure $\mathbb P^y$, both with càdlàg or continuous paths. Then for all $t \ge 0$

$$
\mathbb E [H(X_t, y)] = \int_E \mathbb E^y [H(x, Y_t)] \, \mu(dx) .
$$

If $A$ and $B$ are given by operators, the assumption holds when $H(\cdot, y)$ is in the domain of $A$ and $H(x, \cdot)$ is in the domain of $B$ for all $x \in E$ and $y \in F$, and $G(x, y) = (A H(\cdot, y))(x) = (B H(x, \cdot))(y)$ is bounded and measurable for the product $\sigma$-algebra.

## Depends on

- [Martingale problems](martingale-problems-generic-definition.md)
- [Product σ-algebra from coordinate projections](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/product-sigma-algebras-and-sections/coordinate-product.md)

## Proof depends on

- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Coordinates of a product of probability spaces are independent](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-infinite-pi.md)
- [Differentiating an indefinite integral at a point of continuity](../../../MeasureTheory/differentiation-of-measures/real-line-differentiation/has-deriv-at-integral-iic-of-continuous.md)
- [Measurability of a parameter-dependent kernel integral](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/measurable-kernel-integral.md)

## Expansion

A good expansion takes independent $X$ and $Y$ and integrates the function $(s, r) \mapsto \mathbb E [G(X_s, Y_r)]$ over the triangle $s + r \le T$ in both orders.

## Related topics

- [Uniqueness for martingale problems on a metric space by duality](uniqueness-for-martingale-problems-on-a-metric-space-by-duality.md): the use of the identity

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), <https://onlinelibrary.wiley.com/doi/book/10.1002/9780470316658>, Ch. 4 (duality) (not read; unverified).

The form given here and its proof are derived here.
