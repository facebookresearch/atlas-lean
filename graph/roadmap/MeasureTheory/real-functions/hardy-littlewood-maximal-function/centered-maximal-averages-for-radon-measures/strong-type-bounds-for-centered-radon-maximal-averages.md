# Strong type bounds for centered Radon maximal averages

Let $n\ge1$ and $1<p<\infty$. For every positive Radon measure $\mu$ on $\mathbb R^n$ and every real $f\in L^p(\mathbb R^n;\mu)$, let $M_\mu f$ be the centered maximal function formed with closed balls and with $\mu$ in both the integral and the denominator. Its $L^p$ norm, taken on the support of $\mu$, satisfies

$$
 \|M_\mu f\|_{L^p(\mu)}\le C(n,p)\,\|f\|_{L^p(\mu)},
$$

where $C(n,p)$ is independent of $f$ and $\mu$.

## Depends on

- [Centered maximal function relative to a Radon measure](centered-maximal-function-relative-to-a-radon-measure.md)
- [The space $L^p$ of a measure](../../../lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Regular measure](../../../measures/regular-measures/radon-measures/regular.md)

## Proof depends on

- [Weak type one for centered Radon maximal averages](weak-estimate-from-original-balls-with-bounded-overlap.md)
- [Layer-cake formula for powers](../../../integration/layer-cake-formula/lintegral-rpow-eq-lintegral-meas-le-mul.md)
- [Tonelli's theorem for iterated integrals](../../../integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Input-tail bound for centered Radon maximal averages](input-tail-bound-for-centered-radon-maximal-averages.md)

## Expansion


The essential-supremum estimate bounds the part of the input with $|f|\le\lambda/2$, and the input-tail estimate bounds the superlevel set at height $\lambda$ using weak type one. Complete the weak type one prerequisite for Radon measures, then apply the layer-cake formula and Tonelli's theorem to the tail estimate to obtain the $L^p(\mu)$ norm bound.

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026, [§4.5, Theorem 4.36, second estimate, p. 111](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=114) (strong bound stated; carrying out the deduction is an exercise); [§2.2, Lemma 2.20 and Theorem 2.22, pp. 44–45](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=47) (distribution formula and the Lebesgue-measure argument cited for that deduction).
