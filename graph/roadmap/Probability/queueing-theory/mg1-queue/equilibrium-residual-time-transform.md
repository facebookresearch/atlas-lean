# Laplace–Stieltjes transform of the equilibrium residual time

Let $B$ be a nonnegative random variable with $0<b=E[B]<\infty$. Let $R$ have the equilibrium residual law, with density $\Pr(B>t)/b$ for $t\ge 0$ and zero for $t<0$. For $X=B,R$ put $\widetilde X(s)=E[e^{-sX}]$ for real $s\ge 0$. Then

$$
\widetilde R(s)=\frac{1-\widetilde B(s)}{sb}\quad(s>0),\qquad \widetilde R(0)=1.
$$

The density is required of $R$, not of $B$.

## Depends on

- [Equilibrium residual service time](residual-service-time-seen-by-a-random-arrival.md)

## Proof depends on

- [Tonelli’s theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Laplace transform deficit from the strict tail](laplace-transform-deficit-from-the-strict-tail.md): evaluate the strict-tail integral for $s>0$.
- [Constant functions are integrable on a finite measure space](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integrable-const.md): the constant one is integrable on the probability space and bounds $e^{-sB}$ and $e^{-sR}$ almost surely.
- [Integral of a constant](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-const.md): the expectation of one is one.
- [Bochner integral of a difference](../../../Analysis/harmonic-analysis/real-variable-methods/fractional-maximal-averages-of-sobolev-gradients/integrating-a-difference.md): apply linearity to the integrable functions $1$ and $e^{-sB}$ to get $E[1-e^{-sB}]=1-\widetilde B(s)$.
- [Measurability of nondecreasing functions](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/monotone-measurable.md): apply this to $t\mapsto -\Pr(B>t)$ to get measurability of the strict tail.
- [Integral of a nonnegative integrable function](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/of-real-integral-eq-lintegral-of-real.md): pass from $E[e^{-sR}]$ to the nonnegative integral of the bounded, almost surely nonnegative exponential.
- [Density of the equilibrium residual measure](../equilibrium-residual-service-measures/equilibrium-residual-measure-eq-with-den.md): the density uses the service law on $(t,\infty)$, divided by $b$.
- [Change of variables formula for expected values](../../foundations/laws-of-random-variables-and-identical-distribut/change-of-variables/expectation-change-of-variables.md): take expectations with respect to the law of $R$.
- [Integrating against a measure with a density](../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/lintegral-with-density-eq-lintegral-mul.md): integrate the exponential against that density.
- [Mass of the equilibrium residual measure](../equilibrium-residual-service-measures/equilibrium-residual-measure-univ.md): at $s=0$ the transform is the total mass.

## Expansion

Compare the density calculation in §§7.7–7.8 with the case of an arbitrary
service law. Treat $s=0$ by normalization, not by division by $s$.

## Sources

The source assumes that $B$ has a density. The general case is derived here. The proof is in the commit message.

- I. Adan and J. Resing, *Queueing Systems*, Eindhoven University of Technology lecture notes, <https://www.win.tue.nl/~iadan/queueing.pdf>, §7.7 (the residual density) and §7.8, the display before equation (7.17) (the transform).
