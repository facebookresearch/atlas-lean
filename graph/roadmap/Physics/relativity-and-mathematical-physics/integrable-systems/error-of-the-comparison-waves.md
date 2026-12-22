# Error of the comparison waves in the Schrödinger equation

Let $q=q_1+q_2$ on $(0,\infty)$, with real $q_1\in L^1(0,\infty)$ and real $q_2$ locally absolutely continuous up to $0$, tending to zero at infinity and with $q_2'\in L^1(0,\infty)$. Fix $\lambda>0$. For the comparison wave $w_\pm$ the error in the differential equation is, for almost every $x$ in a tail $(R,\infty)$ on which $\lambda-q_2$ is bounded away from zero,

$$
-w_\pm''(x)+(q(x)-\lambda)w_\pm(x)
=\left(q_1(x)\ \pm\ \frac{i q_2'(x)}{2\sqrt{\lambda-q_2(x)}}\right)w_\pm(x).
$$

## Depends on

- [Comparison waves for a decaying half-line potential](comparison-waves-for-a-decaying-half-line-potential.md)
- [Absolutely continuous function on an interval](../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Chain rule for derivatives of functions of one variable over normed fields](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Derivative of an interval integral at the upper endpoint](../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)
- [The complex exponential is holomorphic and equal to its own derivative](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Iterated derivatives of complex powers at nonzero reals](../../../Analysis/asymptotic-analysis/asymptotic-expansions-of-series-and-integrals/asymptotic-expansions-of-power-sums/ch7-entry1-iterated-deriv-cpow.md): use the first derivative with exponent $1/2$ at the positive argument $\lambda-q_2(x)$, at points where $q_2$ is differentiable.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=264), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.7, pp. 252–253, differentiated comparison matrix in the proof of Lemma 9.37 and the displayed formula for its two error coefficients at the top of p. 253.
