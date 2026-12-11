# Deflection under a centered unit load on a simply supported beam of length two

Set $L=2$, $EI=1$, $a=1$, and $F=1$ in the static point-load problem. The resulting deflection on $[0,2]$ is

$$y(x)=-\frac{(x-1)_+^3}{6}-\frac{x}{4}+\frac{x^3}{12},\qquad (x-1)_+=\max(x-1,0).$$

The formula is cubic on either side of the load. Its fourth derivative in the beam equation is distributional, not an ordinary fourth derivative at $x=1$.

## Depends on

- [Static point-load problem with two simple supports](finite-beam-with-an-interior-point-load.md)
- [Unit step path](../../../../Probability/central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/step-ind.md): the shifted cubic is gated by the unit step at the load; its value at the jump does not affect the profile.
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Integral against a scalar point-mass measure](../../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/complex-integral-dirac.md): with the spatial one-sided transform, the interior unit mass gives $e^{-s}$; the downward orientation supplies the minus sign.
- [Laplace transform of a derivative](../../../../Analysis/harmonic-analysis/integral-transforms/laplace-transform/laplace-transform-of-a-derivative.md): the classical identity supplies the initial-data terms on smooth pieces, not the jump rule by itself. With $c_1=y^{\prime}(0)$ and $c_2=y^{(3)}(0)$ the half-line transform calculation before enforcing the right pin gives $Y(s)=c_1/s^2+c_2/s^4-e^{-s}/s^4$.
- [Is Simply Supported Solution](../prismatic-members/is-simply-supported-solution.md): the remaining pin equations at $x=2$ give $-1+2c_2=0$ and $-1/6+2c_1+4c_2/3=0$, hence $c_2=1/2$ and $c_1=-1/4$.

## Expansion

Attach the distributional derivative and shifted cubic transform steps in Example 6.4.3, p. 318, using the polynomial transform pair in Table 6.1, p. 295, and the second shifting property (6.1), p. 302.

## Related topics

- [Deflection of a simply supported beam under uniform load](../../euler-bernoulli-beam-under-uniform-load/uniform-load-deflection.md): a uniform load instead gives a quartic profile and the base convention takes positive displacement downward.
- [Infinite beam on a Winkler foundation under a point load](../infinite-beam-on-a-winkler-foundation-under-a-point-load.md): the infinite supported beam has a foundation term and far-field conditions, not two finite pin conditions.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §6.4.4, Example 6.4.3, pp. 317–318, especially the spatial Laplace calculation and boundary equations on p. 318, which give $y(x)=-\tfrac{(x-1)^3}{6}u(x-1)-\tfrac x4+\tfrac{x^3}{12}$ by a formal transform calculation; second shifting property (6.1), p. 302, and Table 6.1, p. 295. The distributional reading of the fourth derivative is this page's.
