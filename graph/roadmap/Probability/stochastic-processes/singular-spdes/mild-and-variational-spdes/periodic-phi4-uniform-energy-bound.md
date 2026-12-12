# Initial-data-independent energy bound for periodic Φ⁴₂

Use the [periodic shifted remainder equation](periodic-phi4-shifted-local-lifespan.md) with $A_0=a_3>0$ and lower coefficients $A_1,A_2,A_3$. For $T>0$ let $v\in C((0,T],\mathcal C^\beta)$ solve it with $x\in\mathcal C^{-\alpha_0}$, using the stochastic coefficient paths defined from the shifted Wick fields and the exponent hypotheses of the short-time theorem. Take an even integer $p\ge2$, $0<\alpha<1/[2(p+2)]$ sufficiently small for the equation, and a sufficiently small time-weight exponent $\alpha'>0$ for the bound below. Use $\|v\|_{L^p}^p=\int_{\mathbb T^2}|v|^p\,dz$ on the unit period square and set $\lambda=(p+2)/p$.

There are positive exponents $q_{ji}$ ($0\le j\le2$, $1\le i\le5$) and $C<\infty$, independent of $x$, such that for $0<t\le T$,

$$
\|v(t)\|_{L^p}^p\le C\max\left\{ t^{-p/2},\ \left(\sum_{j=0}^2\sum_{i=1}^5 t^{-\alpha' q_{ji}}
\sup_{0<r\le t}r^{\alpha'q_{ji}}\|A_{3-j}(r)\|_{\mathcal C^{-\alpha}}^{q_{ji}}\right)^{1/\lambda}\right\}.
$$

For these stochastic coefficients the right-hand side is almost surely finite and uses no noise after $t$. The time weight and the coefficient norm are inside the same supremum.

## Depends on

- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Short-time control for the shifted periodic Φ⁴₂ remainder](periodic-phi4-shifted-local-lifespan.md)
- [Shifted Wick powers for the periodic stochastic quantization equation](periodic-shifted-wick-powers.md) (weighted norm and time-zero convention)

## Proof depends on

- [Comparison of $L^p$ seminorms on a finite measure space](../../../../MeasureTheory/lp-spaces/inclusions-between-lp-spaces/finite-measure-spaces/e-lp-norm-le-e-lp-norm-mul-rpow-measure-univ.md)
- [Even-power energy identity for the periodic Φ⁴₂ remainder](periodic-phi4-energy-identity.md)
- [Besov dual pairing on the torus](periodic-besov-dual-pairing.md)
- [Comparison for superlinear damping with bounded forcing](superlinear-damping-comparison.md)

## Expansion

Record the lower-order absorption estimates (3.15)–(3.22), including the interpolation bound (A.10) and the choice (3.12). State the differential inequality in $f=\|v\|_{L^p}^p$ on $[t/2,t]$ before invoking the comparison. State the weighted-coefficient bound from (2.8) and (3.4) using a local norm exponent no greater than $\alpha'/2$ for this estimate. Do not infer finiteness using only the local norm with exponent $\alpha'$; its third coefficient has a different weight.

## Sources

- P. Tsatsoulis and H. Weber, *Spectral gap for the stochastic quantization equation on the 2-dimensional torus*, Ann. Inst. H. Poincaré Probab. Statist. 54 (2018), 1204–1249, [journal version](https://doi.org/10.1214/17-AIHP837), (2.8), p. 1209, (3.3)–(3.4), p. 1211, Proposition 3.7, (3.11)–(3.23), pp. 1215–1218; Lemma 3.8, pp. 1218–1219; Propositions A.8–A.9, pp. 1242–1243.
