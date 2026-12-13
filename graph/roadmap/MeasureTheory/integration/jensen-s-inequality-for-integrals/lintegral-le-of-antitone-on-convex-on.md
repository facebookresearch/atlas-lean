# Comparison of integrals of decreasing convex functions

Let `μ` and `μ'` be positive
measures on `(0, ∞)`, finite on each interval `(0, c]` but possibly of infinite total mass, such
that

$$\int_0^x \mu((0, t])\,dt \le \int_0^x \mu'((0, t])\,dt \qquad \text{for every } x \ge 0.$$

Let `φ : (0, ∞) → ℝ` be convex, with `φ(t) = 0` for every `t ≥ t_0`, for some `t_0 > 0`.
Antitonicity on `(0, ∞)` follows from convexity and the full zero tail. Then `φ ≥ 0` on `(0, ∞)`
and the lower integrals satisfy

$$\int \varphi\,d\mu \le \int \varphi\,d\mu',$$

as an inequality in `[0, ∞]`.

Here the measures are measures `μ`, `μ'` on `ℝ` restricted to `Ioi 0`, the integrals of the
hypothesis are lower Lebesgue integrals over `Ioc 0 x`, and the conclusion compares the lower
Lebesgue integrals of `ENNReal.ofReal ∘ φ` over `Ioi 0`. For probability measures this is the
comparison behind second-order stochastic dominance, applied to the increasing concave function
`-φ`; those statements concern integrable random variables on a probability space and do not cover
infinite measures.

## Sources

- J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323, §3.3, the end of the proof of Lemme 3 (p. 316): "Le lemme en résulte, compte tenu des hypothèses faites sur `μ_1` et `μ'_1`".
