# A nonzero combination of two opposite plane waves plus a vanishing term neither tends to zero nor is square-integrable on a half-line

Let $k\ne0$ be real, let $c_1,c_2\in\mathbb C$ be not both zero, let $a\in\mathbb R$, and let $r:[a,\infty)\to\mathbb C$ be measurable with $r(x)\to0$ as $x\to\infty$. Put

$$
f(x)=c_1e^{ikx}+c_2e^{-ikx}+r(x)\qquad(x\ge a).
$$

**Lemma.** $f(x)$ does not tend to $0$ as $x\to\infty$, and $\int_a^\infty|f(x)|^2\,dx=\infty$. The same holds on $(-\infty,a]$ as $x\to-\infty$.

## Depends on

- [Power series of the exponential function](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md), for the complex exponential $e^{z}=\sum_{n\ge0}z^n/n!$.
- [Lower Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md), for $\int_a^\infty|f|^2\in[0,\infty]$.

## Proof depends on

- [The complex exponential is holomorphic and equal to its own derivative](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md), restricted to the real variable $t$ (plain text; Mathlib, `HasDerivAt.comp_ofReal`), with the chain rule (plain text; Mathlib, `HasDerivAt.comp`), for $\frac{d}{dt}e^{2ikt}=2ik\,e^{2ikt}$.
- The real part is a continuous real-linear map on $\mathbb C$ and so commutes with differentiation (plain text; Mathlib, `Complex.reCLM`), for the primitive of $2\operatorname{Re}(c_1\overline{c_2}e^{2ikt})$.
- [Modulus of the complex exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md), for $|e^{\pm ikt}|=1$ at real $k$ and $t$.
- [Addition law for the complex exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/addition-law-for-the-complex-exponential.md) and [Equality of unit-circle exponentials](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/equality-of-unit-circle-exponentials.md), for $e^{2ik(t+T)}=e^{2ikt}$ with $T=2\pi/|k|$.
- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md), for $\int_x^{x+T}e^{\pm2ikt}\,dt=0$.
- [Lebesgue measure of a closed interval](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/closed-interval.md), for $\int_x^{x+T}1\,dt=T$.
- [Triangle inequality for the $L^p$ seminorm](../../../MeasureTheory/lp-spaces/triangle-inequality-for-lp-seminorms/e-lp-norm-add-le.md), with $p=2$ on an interval.
- The integral of a nonnegative function over a countable union of disjoint measurable sets is the sum of the integrals over the pieces (plain text; Mathlib, `MeasureTheory.lintegral_iUnion`).

## Expansion

- Formalize the lemma.

## Sources

- Derived here.
