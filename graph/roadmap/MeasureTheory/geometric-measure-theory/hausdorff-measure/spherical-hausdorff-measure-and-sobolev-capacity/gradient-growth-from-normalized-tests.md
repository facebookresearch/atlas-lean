# Gradient growth at a point common to the test neighborhoods

Let $n\ge 2$ be an integer, $1<p<n$, and $x\in\mathbb R^n$. For each positive integer $i$, let $u_i\in W^{1,p}(\mathbb R^n)$ be real, satisfy $0\le u_i\le 1$ Lebesgue-almost everywhere, and equal $1$ Lebesgue-almost everywhere on some open set $O_i$ containing $x$. Suppose that the series $\sum_{i=1}^{\infty}u_i$ equals a real $u\in W^{1,p}(\mathbb R^n)$ Lebesgue-almost everywhere. Then for every real $s>n-p$,

$$
\limsup_{r\downarrow 0}r^{-s}\int_{B(x,r)}|\nabla u(y)|^p\,dy=+\infty.
$$

Here $B(x,r)=\{y\in\mathbb R^n:|y-x|<r\}$ for $r>0$, $|\cdot|$ is Euclidean length, $\nabla u$ is the weak gradient, and the integral is with respect to Lebesgue measure.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Weak derivative](../../../../Analysis/function-spaces/sobolev-embedding-theorem/is-weak-deriv.md)
- [Lebesgue integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Almost everywhere](../../../measures/measures-and-countable-additivity/measures/ae.md)
- [Topological space](../../../../Topology/topological-spaces/topological-space.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)

## Proof depends on

- [Hölder's inequality for functions with values in $[0, \infty]$](../../../lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)
- [Poincaré–Wirtinger inequality on bounded connected C¹ domains](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/poincare-wirtinger-inequality-on-domains.md)
- [The geometric series of a real ratio r with |r| < 1 sums to 1/(1 − r)](../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md)

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Department of Mathematics, Aalto University, 2026 edition, [§4.2, Theorem 4.18, proof steps (2)–(3), including (4.19), pp. 104–105](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=107).
