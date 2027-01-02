# The slit-strip extremal potential and zero law

Write $c'=c-1$, $x_*=\operatorname{arsinh}(1)/\pi$, $S=\{b=x+iy:|y|<1/2\}$, and $L(x)=2\pi|x|/3$. Let $D$ be $S$ minus the two real slits $|x|\ge x_*$. For $c\ge40$ use the variable $t=c'b^2/3$. The potential $U$ is the harmonic function on $D$, continuous to the horizontal edges and both lips and tips of the slits, zero on the edges, equal to $-L(x)$ on the slits, and of at most linear growth in $|x|$. Extend it across each slit by that boundary value. Equivalently, put $p(b)=\pi^{-1}\operatorname{arsinh}(-i\sinh(\pi b))$ on the principal branch and

$$
U(b)=U_0+\frac{4\pi}{3}\operatorname{Im}\int_0^b p(z)\,dz,
\qquad U_0=-L(x_*)+\frac43\int_0^{x_*}\arcsin(\sinh(\pi s))\,ds.
$$

The path is in $D$. Its zero law is the measure $(2\pi)^{-1}\Delta U$ in the strip, supported on the real slits with density

$$
\rho_U(x)=\frac{4}{3\pi}\operatorname{arcosh}(\sinh(\pi|x|)),\qquad |x|\ge x_*.
$$

On the right slit the site count $N(x)=\frac12\int_{x_*}^x\rho_U(s)\,ds$ satisfies $N(x)\sim\kappa_{\mathrm{tip}}(x-x_*)^{3/2}$ as $x\downarrow x_*$, where $\kappa_{\mathrm{tip}}=4\,2^{3/4}/(9\sqrt\pi)$. The half converts multiplicity-counted zeros to sites. On $0<\delta\le x_*$ the Cardy deficit is

$$
\kappa(\delta)=-(U+L)(x_* - \delta)=\frac{4}{3}\int_{x_* - \delta}^{x_*}\bigl[\pi/2-\arcsin(\sinh(\pi s))\bigr]\,ds.
$$

## Depends on

- [Is Harmonic On](../../../Analysis/potential-theory/uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Complex hyperbolic sine](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-hyperbolic-sine.md)
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [Principal logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/principal-logarithm.md)
- [Inverting sine on its increasing half-period](../../../Analysis/special-functions/elementary-transcendental-functions/principal-real-arcsine/inverting-sine-on-its-increasing-half-period.md)
- [Complex integral along a piecewise smooth path](../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/integral-on-a-piecewise-smooth-plane-path.md)
- [Oriented interval integral](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Action of a differential operator on distributions](../../../Analysis/distributions/distributional-derivatives/action-of-a-differential-operator-on-distributions.md)
- [Real power of a real number](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Relative error of smaller order](../../../Analysis/asymptotic-analysis/asymptotic-equivalence/relative-error-of-smaller-order.md)

## Proof depends on

- [Holomorphic function](../../../Analysis/complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)
- [Vanishing of closed-path integrals in the presence of a primitive](../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/closed-path-integrals-of-a-function-with-a-primitive.md)
- [Harmonicity of the real and imaginary parts of a holomorphic function](../../../Analysis/potential-theory/harmonic-functions-in-the-plane/harmonicity-of-real-and-imaginary-parts.md)
- [Weak maximum principle for harmonic functions](../../../Analysis/potential-theory/maximum-principle-for-harmonic-functions/exists-mem-frontier-is-max-on-of-harmoni.md)
- [Complex hyperbolic cosine](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-hyperbolic-cosine.md)
- [The complex exponential is holomorphic and equal to its own derivative](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Integral of the inverse hyperbolic cosine at a linear onset](../../../Analysis/special-functions/elementary-transcendental-functions/inverse-hyperbolic-functions/integral-of-arcosh-at-a-linear-onset.md)

## Expansion

- The principal branch on the slit strip and its primitive.
- Boundary values at the edges, slit lips and tips, and uniqueness under the linear growth bound.
- The distributional Laplacian on the slits, including the absence of atoms at the tips.
- The Cardy deficit identity.

## Sources

- Claude (Anthropic), *The spinless modular bootstrap at large central charge*, version 1 (November 2026), (2.17)–(2.18), p. 12 (not read; unverified).
- Claude (Anthropic), *The spinless modular bootstrap at large central charge*, version 1 (November 2026), Lemma 6.5, (6.16)–(6.18), p. 32 (not read; unverified).
- Claude (Anthropic), *The spinless modular bootstrap at large central charge*, version 1 (November 2026), Definition 6.6 and (6.21)–(6.22), p. 34 (not read; unverified).
- Claude (Anthropic), *The spinless modular bootstrap at large central charge*, version 1 (November 2026), Lemma 6.7 and (6.24), p. 35 (not read; unverified).
