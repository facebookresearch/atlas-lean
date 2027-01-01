# Uniqueness for martingale problems on a metric space by duality

Let $E$ be a metric space with its Borel $\sigma$-algebra, let $A$ be a set of pairs of bounded measurable functions on $E$, and fix a path class, càdlàg or continuous, for the solutions of the [martingale problems](martingale-problems-generic-definition.md) for $A$. Let $F$ be a measurable space and $H : E \times F \to \mathbb R$ a bounded function that is measurable for the product $\sigma$-algebra. Suppose that the functions $H(\cdot, y)$, $y \in F$, determine probability measures on $E$: if

$$
\int_E H(x, y) \, \nu_1(dx) = \int_E H(x, y) \, \nu_2(dx) \qquad \text{for all } y \in F ,
$$

then $\nu_1 = \nu_2$. For every $y \in F$ let $(Y^y_t)_{t \ge 0}$ be a family of random variables with values in $F$ on a probability space with the measure $\mathbb P^y$, which may depend on $y$. These families are fixed before any solution is considered.

Suppose that for every probability measure $\mu$ on $E$, every solution $X$ of the $(A, \mu)$ martingale problem in the path class, every $t \ge 0$ and every $y \in F$,

$$
\mathbb E [H(X_t, y)] = \int_E \mathbb E^y [H(x, Y^y_t)] \, \mu(dx) .
$$

Then for every $\mu$ any two solutions of the $(A, \mu)$ martingale problem in the path class have the same finite-dimensional distributions.

The hypothesis covers every initial law, because the lemma on one-time marginals requires it. The Markov property of the families $(Y^y_t)$ is not needed.

## Depends on

- [Martingale problems](martingale-problems-generic-definition.md)
- [Product σ-algebra from coordinate projections](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/product-sigma-algebras-and-sections/coordinate-product.md)

## Proof depends on

- [Uniqueness of one-time marginals implies uniqueness of finite-dimensional distributions for martingale problems](from-one-time-marginal-uniqueness-to-fdd-uniquen.md)
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Measurability of a parameter-dependent kernel integral](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/measurable-kernel-integral.md)

## Expansion

A good expansion shows that the right side of the identity is defined and does not depend on the solution, and applies the lemma on one-time marginals.

## Related topics

- [The duality identity for two martingale problems with dual generators](duality-identity-from-dual-generators.md): a condition under which the identity holds

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), <https://onlinelibrary.wiley.com/doi/book/10.1002/9780470316658>, Ch. 4 (duality) (not read; unverified).

The form given here and its proof are derived here.
