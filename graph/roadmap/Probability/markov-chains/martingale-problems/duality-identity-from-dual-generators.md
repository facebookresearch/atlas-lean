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

- [First properties of solutions of a martingale problem](first-properties-of-solutions-of-a-martingale-problem.md), item 1, for the measurability of $(s,\omega)\mapsto X_s(\omega)$ on $[0,t]\times\Omega$ for càdlàg or continuous paths, and the same for $Y$.
- [Product integral as an iterated integral](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md), for writing expectations on the product space, and time integrals of them, as iterated integrals; the integrands are bounded and measurable on products of the sample spaces with bounded time intervals $[0,t]$, hence integrable for these finite measures (plain text; Mathlib, `MeasureTheory.Integrable.of_bound`).
- [Norm of an integral under a constant bound](../../../Analysis/harmonic-analysis/real-variable-methods/fractional-maximal-averages-of-sobolev-gradients/integral-norm-under-a-constant-bound.md): on the product probability space, $|G|\le M$ gives $|\mathbb E[G(X_u,Y_v)]|\le M$ (Mathlib, `MeasureTheory.norm_integral_le_of_norm_le_const`), the bound $|g|\le M$ used in the Lipschitz step.
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md), for exchanging the order of these iterated integrals, in particular over the triangle $\{u,v\ge0,\ u+v\le t\}$ in both orders, all integrands being bounded and measurable.
- [Coordinates of a product of probability spaces are independent](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-infinite-pi.md), for independent copies of $X$ and $Y$ on the product of their probability spaces.
- [Measurability of a parameter-dependent kernel integral](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/measurable-kernel-integral.md), for the measurability of the expectations $(u,v)\mapsto\mathbb E[G(X_u,Y_v)]$ and $x\mapsto\mathbb E^y[H(x,Y_t)]$, applied to positive and negative parts.
- [Derivative of an interval integral at the upper endpoint](../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md), for differentiating $t\mapsto\int_0^t$ of a continuous function.
- [Reflection of an interval integral](../../../Algebra/zeros-of-polynomials/l1-norm-and-root-bounds-for-polynomials/sparse-coefficient-bounds-from-mahler-measure/reflection-of-an-interval-integral.md), for the substitution $r=t-s$ on $[0,t]$.
- [Change of variables formula for expected values](../../foundations/laws-of-random-variables-and-identical-distribut/change-of-variables/expectation-change-of-variables.md), for $\mathbb E[f(X_0)]=\int_Ef\,d\mu$ when $X_0$ has law $\mu$.
- A martingale has constant expectation (plain text; Mathlib, `MeasureTheory.Martingale.setIntegral_eq` with the whole space), interval integrals over adjacent intervals add (plain text; Mathlib, `intervalIntegral.integral_add_adjacent_intervals`), and an interval integral of a function bounded by $M$ is at most $M$ times the length (plain text; Mathlib, `intervalIntegral.norm_integral_le_of_norm_le_const`).

## Expansion

- Formalize the statement.

## Related topics

- [Uniqueness for martingale problems on a metric space by duality](uniqueness-for-martingale-problems-on-a-metric-space-by-duality.md): the use of the identity

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), <https://onlinelibrary.wiley.com/doi/book/10.1002/9780470316658>, Ch. 4 (duality) (not read; unverified).

The form given here and its proof are derived here.
