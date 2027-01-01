# Laplace transform deficit from the strict tail

Let $B$ be a nonnegative real random variable on a probability space.
For every real $s>0$,

$$
\mathbb E[1-e^{-sB}]=s\int_0^\infty e^{-st}\Pr(B>t)\,dt.
$$

The integral is with respect to Lebesgue measure and is finite. The law of
$B$ may have atoms, including at zero, and no finite first moment is assumed.

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Law of a random element](../../foundations/probability-measures/probability-measure-map.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Change of variables formula for expected values](../../foundations/laws-of-random-variables-and-identical-distribut/change-of-variables/expectation-change-of-variables.md): express the expectation using the law of $B$.
- [Integral of a nonnegative integrable function](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/of-real-integral-eq-lintegral-of-real.md): the bounded variable $1-e^{-sB}$ is nonnegative, so its expectation agrees with the nonnegative integral in the layer-cake formula.
- [Derivative of the real exponential](../../../Analysis/ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/green-functions-for-dirichlet-problems/real-exponential-derivative.md): evaluate the derivative of the exponential at $-st$.
- [Chain rule for derivatives of functions of one variable over normed fields](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): over $\mathbb R$, compose with $t\mapsto -st$ to obtain $-s e^{-st}$.
- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): integrate $s e^{-st}$ from zero to a realized value of $B$.
- [Weighted layer cake with strict upper level sets](../../../MeasureTheory/integration/layer-cake-formula/weighted-layer-cake-with-strict-upper-level-sets.md): use $f=B$ and $g(t)=s e^{-st}$.
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md): equivalently exchange the integrals of $s e^{-st}\mathbf{1}_{\{0<t<B\}}$.

## Expansion

Formalize the strict-tail identity without assuming a density. Include the
case of a point mass at zero, when both sides vanish.

## Sources

Derived from the weighted layer-cake formula and the integral of the exponential.
