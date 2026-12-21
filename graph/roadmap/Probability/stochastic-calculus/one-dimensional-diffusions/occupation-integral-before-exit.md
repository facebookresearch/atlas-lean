# Occupation integral before exit from an interval

Let $X$ be a regular one-dimensional diffusion without interior killing on
$(a,b)$, started at $p\in(a,b)$. Assume continuous drift and continuous
strictly positive infinitesimal variance in the interior, finite scale limits
$S(a),S(b)$ and two accessible endpoints. Write $T^*=\inf\{t\ge0:X_t\notin(a,b)\}$.
Use the [interval Green density](interval-green-density.md) $G_{a,b}$,
with the speed density already included.

For nonnegative measurable $f$, the formula below is the
[Green-function occupation identity](../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/green-function-occupation-times-and-mean-exit-ti.md)
in $[0,\infty]$, with $m(dy)=m(\xi)\,d\xi$ in the variable $\xi$.

For signed continuous $f:(a,b)\to\mathbb R$ with
$\int_a^b G_{a,b}(p,\xi)|f(\xi)|\,d\xi<\infty$, the identity extends to

$$\mathbb E_p\!\int_0^{T^*}f(X_t)\,dt
=\int_a^b K_{a,b}(p,\xi)f(\xi)m(\xi)\,d\xi
=\int_a^b G_{a,b}(p,\xi)f(\xi)\,d\xi,$$

with all terms finite. The integrability condition holds for every bounded
continuous $f$.

## Depends on

- [Green density on a stopping interval](interval-green-density.md)
- [Scale and first exit from an interval](../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/scale-function-and-exit-probabilities-for-one-di.md)

## Proof depends on

- [Green function, occupation times and mean exit times of a one-dimensional diffusion](../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/green-function-occupation-times-and-mean-exit-ti.md)
- [Accessible endpoints give almost sure exit with finite mean exit time](../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/finite-accessibility-integrals-at-both-endpoints.md)

## Expansion

- Absolute integrability of the occupation integral for continuous $f$ with $\int_a^b G_{a,b}(p,\xi)|f(\xi)|\,d\xi<\infty$.
- The occupation identity for such signed tests.

## Sources

Only the extension to absolutely integrable signed tests is derived here.

- S. Karlin and H. M. Taylor, *A Second Course in Stochastic Processes*, Academic Press, New York, 1981, Chapter 15 (functionals of the diffusion stopped on leaving an interval, and the Green's function in terms of the scale function and speed density).
- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer, New York (2008), Chapter 7, Sections 7.3–7.7 (the diffusion facts cited above from Karlin and Taylor, Chapter 15). <https://doi.org/10.1007/978-0-387-78168-6>
