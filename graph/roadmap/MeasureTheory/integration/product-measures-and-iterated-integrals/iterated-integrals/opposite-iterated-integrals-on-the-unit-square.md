# Opposite iterated integrals on the unit square

On the unit square with Lebesgue measure in each coordinate, set $f(x,y)=(x-y)/(x+y)^3$ away from $(0,0)$ and assign it value zero there. Both orders of iterated integration give finite numbers, but not the same number:

$$\int_0^1\!\left(\int_0^1 f(x,y)\,dx\right)dy=-\frac12,\qquad \int_0^1\!\left(\int_0^1 f(x,y)\,dy\right)dx=\frac12.$$

Thus $f$ is not integrable for product Lebesgue measure. Each inner integral in the displays is taken for almost every value of the outer variable; no finite integral along the exceptional edge is required.

## Depends on

- [Bochner integral](../../nonnegative-lebesgue-integral/lebesgue-integral/integral.md): use Lebesgue integration, with exceptional outer coordinates immaterial.
- [Lebesgue measure on the real line](../../../lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md): both factors use the same finite restriction of real Lebesgue measure to $[0,1]$.

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): for $y>0$ a primitive in $x$ is $-x/(x+y)^2$, giving $-1/(1+y)^2$ between zero and one. Its integral in $y$ is $-1/2$. Reversing the coordinates reverses the sign, since $f(y,x)=-f(x,y)$.
- [Fubini's theorem for iterated integrals](integral-integral-swap.md): if $f$ were integrable for the product measure, these two iterated integrals would agree. Both measures are finite; it is integrability of the function that fails.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=333), 2nd ed., AMS Graduate Studies in Mathematics 157, Appendix A.6, Theorem A.27(ii), p. 320 and the example immediately after its proof, p. 321. The example explicitly evaluates both orders and states nonintegrability.
