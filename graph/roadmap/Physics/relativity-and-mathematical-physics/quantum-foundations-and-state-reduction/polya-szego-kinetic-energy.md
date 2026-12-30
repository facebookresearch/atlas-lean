# Pólya–Szegő inequality for the kinetic energy

For every $u\in H^1(\mathbb R^3;\mathbb C)$ its symmetric decreasing
rearrangement $u^*$ belongs to $H^1(\mathbb R^3;\mathbb R)$ and satisfies

$$
\int_{\mathbb R^3} |\nabla u^*(x)|^2\,dx
\le \int_{\mathbb R^3} |\nabla u(x)|^2\,dx.
$$

Here $H^1=W^{1,2}$ uses Lebesgue measure. For complex functions both real and
imaginary parts must belong to the real space. The squared gradient length is
the sum of the squared moduli of the three weak first derivatives.

## Depends on

- [Symmetric decreasing rearrangement](symmetric-decreasing-rearrangement.md)
- [Sobolev space on Euclidean space](../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Weak derivative](../../../Analysis/function-spaces/sobolev-embedding-theorem/is-weak-deriv.md)

## Proof depends on

- [Layer-cake formula for powers](../../../MeasureTheory/integration/layer-cake-formula/lintegral-rpow-eq-lintegral-meas-le-mul.md): compare the squared norms using the distribution of the modulus.
- [Smooth compactly supported approximation on Euclidean space](../../../Analysis/function-spaces/sobolev-embedding-theorem/zero-extension-and-interior-approximation/zero-boundary-sobolev-space-on-all-of-euclidean-space.md)
- [Weak lower semicontinuity of convex functions](../../../Analysis/hilbert-spaces/weak-lower-semicontinuity-and-minimization/weak-lower-semicontinuity-of-convex-functions.md): applied to squared gradient norms.

## Expansion

Distinguish passage from a complex function to its modulus, the gradient
estimate for rearranging nonnegative smooth data, and the limit argument
using continuity of rearrangement in $L^2$.

Source check: verify separately the gradient bounds for the modulus and its rearrangement.

## Sources

- E. H. Lieb and M. Loss, *Analysis*, 2nd ed., American Mathematical Society (2001), Theorem 7.17 (rearrangement) and Theorem 7.21 (diamagnetic inequality with zero vector potential) (not read; unverified).
