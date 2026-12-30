# Poincaré estimate for Sobolev ball averages

Let $n\ge 1$ and $1<p<\infty$. For an open Euclidean ball $B=B(x,r)$ with $x\in\mathbb R^n$ and $r>0$, write $|B|$ for its Lebesgue volume and $u_B=|B|^{-1}\int_B u(y)\,dy$. There is a constant $C=C(n,p)$ such that for every real $u\in W^{1,p}(\mathbb R^n)$ and every such ball,

$$
\left(\frac{1}{|B|}\int_B |u(y)-u_B|^p\,dy\right)^{1/p}
\le C r\left(\frac{1}{|B|}\int_B |\nabla u(y)|^p\,dy\right)^{1/p}.
$$

The gradient is weak, with Euclidean length. The ball on the right is the same as on the left.

## Depends on

- [Euclidean space](../../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [Sobolev space on Euclidean space](../../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Weak derivative](../../../../Analysis/function-spaces/sobolev-embedding-theorem/is-weak-deriv.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Euclidean volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Spatial mean](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/spatial-mean.md)
- [Lebesgue integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)

## Proof depends on

- [Ball mean oscillation bounded by the gradient potential](../../../../Analysis/function-spaces/sobolev-embedding-theorem/endpoint-sobolev-poincare-on-balls/ball-mean-oscillation-bounded-by-the-gradient-potential.md): the almost-everywhere estimate for $n\ge 2$.
- [Local Riesz potential bound by ball averages](../../../../Analysis/harmonic-analysis/real-variable-methods/fractional-integration-and-riesz-potentials/local-riesz-potential-bound-by-ball-averages.md): the order-one estimate for $n\ge 2$.
- [Centered maximal function on Euclidean space](../../../../Analysis/harmonic-analysis/real-variable-methods/sobolev-regularity-of-maximal-functions/centered-maximal-function-on-euclidean-space.md)
- [Strong type bounds for centered Radon maximal averages](../../../real-functions/hardy-littlewood-maximal-function/centered-maximal-averages-for-radon-measures/strong-type-bounds-for-centered-radon-maximal-averages.md): the Lebesgue measure case, applied to the gradient length restricted to the ball.
- [Null spheres for additive Haar measures](null-spheres-for-additive-haar-measures.md): the boundary in the closed-ball formulation of the maximal bound.

## Expansion

Supply the pointwise estimate by the centered maximal function of the restricted gradient used in Theorem 5.25 (Remark 5.23(1)). Include the one-dimensional case: the two potential bounds above require $n\ge 2$. See also the interval case of Theorem 3.12.

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026, [§5.3, Theorem 5.25 and proof, p. 136](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=139), [Remark 5.23(1), pp. 134–135](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=137) and [§5.1, Definition 5.1 and Theorem 5.3(2), pp. 121–122](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=124). For the averaging convention and the cube estimate see [§3.2, p. 70, Theorem 3.12](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=73).
