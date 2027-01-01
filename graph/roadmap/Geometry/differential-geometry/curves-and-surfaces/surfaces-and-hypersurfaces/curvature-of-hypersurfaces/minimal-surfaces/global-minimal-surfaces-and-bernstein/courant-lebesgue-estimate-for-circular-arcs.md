# Courant–Lebesgue estimate for circular arcs

Let $D$ be the open unit disk in the plane and let $F:\overline D\to\mathbb R^n$ be smooth up to the boundary. Use the Dirichlet energy

$$
E(F)=\frac12\int_D\bigl(\|F_u\|^2+\|F_v\|^2\bigr)\,du\,dv,
$$

where $u,v$ are Cartesian coordinates. Fix any $p\in\mathbb R^2$. For $r>0$, let $\ell(r)$ be the length traced by $F$ along the part of the circle of center $p$ and radius $r$ inside $D$. Count repetitions, take a full circle once and assign length zero to an empty intersection. Equivalently, with $c_r(t)=p+r(\cos t,\sin t)$,

$$
\ell(r)=\int_{\{t\in(-\pi,\pi):\ c_r(t)\in D\}}
\left\|\frac{d}{dt}F(c_r(t))\right\|\,dt.
$$

For any real numbers $0<a<b$ there is a radius $\rho\in[a,b]$ with

$$
\ell(\rho)^2\le\frac{4\pi E(F)}{\log(b/a)}.
$$

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../../../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [Open unit disc](../../../../../../../Analysis/complex-analysis/geometric-function-theory/riemann-mapping-theorem/unit-disk.md): identify the complex plane with the real coordinate plane.
- [Continuous differentiability on a set](../../../../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Lebesgue integral](../../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Real logarithm](../../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Length of a $C^1$ curve](../../../../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/curve-length-eq-integral-norm-deriv.md): compute the traced length by integrating speed on each angular interval.
- [Fréchet derivative of a composition](../../../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md): differentiate the circular parametrization followed by the map.
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): use exponents $2,2$ for the speed and the constant function one.
- [The radial factor in the plane integral](../../../../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/integration-in-planar-polar-coordinates/the-radial-factor-in-the-plane-integral.md): use polar coordinates centered at $p$ after translation.
- [Product integral as an iterated integral](../../../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md): integrate in the angular variable first.
- [Monotonicity of the integral of integrable functions](../../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md): bound the angular contribution by the full energy density.

## Sources

- Otis Chodosh, [*Introduction to Minimal Surfaces*](https://web.stanford.edu/~ochodosh/Math286-min-surf.pdf), Stanford Math 286, Winter 2025, dated September 15, 2025, §3, equation (3.3), p. 5, and Lemma 3.13 and its proof, p. 7.
- Mathlib, [`MeasureTheory.integral_add_left_eq_self`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Group/Integral.lean#L89-L95 "MeasureTheory.integral_add_left_eq_self") for translation of the integral, [`integral_inv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Integrals/Basic.lean#L212-L216 "integral_inv") for the radial weight and [`MeasureTheory.exists_le_setAverage`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Average.lean#L589-L592 "MeasureTheory.exists_le_setAverage") for the choice of radius.
