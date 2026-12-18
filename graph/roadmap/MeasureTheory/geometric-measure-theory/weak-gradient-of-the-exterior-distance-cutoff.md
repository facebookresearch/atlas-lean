# Weak gradient of the exterior distance cutoff

Let $n\ge2$ and let $\Omega\subset\mathbb R^n$ be a bounded domain with smooth boundary. For $\varepsilon>0$ put

$$
d(x)=\inf_{y\in\Omega}|x-y|,\qquad
A_\varepsilon=\{x:0<d(x)<\varepsilon\},\qquad
u_\varepsilon(x)=\max\{1-d(x)/\varepsilon,0\}.
$$

Then $u_\varepsilon$ is compactly supported, equals one on $\overline\Omega$, and belongs to $W^{1,1}(\mathbb R^n)$. Its weak gradient agrees with the classical gradient Lebesgue-almost everywhere and satisfies

$$
|\nabla u_\varepsilon(x)|\le \varepsilon^{-1}\mathbf 1_{A_\varepsilon}(x)
\quad\text{for Lebesgue-almost every }x\in\mathbb R^n.
$$

The norm is Euclidean and $\mathbf 1_{A_\varepsilon}$ is one on the indicated set and zero elsewhere.

## Depends on

- [Has Smooth Boundary](../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/has-smooth-boundary.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Weak derivative](../../Analysis/function-spaces/sobolev-embedding-theorem/is-weak-deriv.md)
- [Almost everywhere](../measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [The distance to a set is 1-Lipschitz](../../Topology/metric-spaces/distance-to-a-set.md)
- [The distance to a nonempty set vanishes exactly on its closure](../../Topology/metric-spaces/distance-to-a-set-vanishes-exactly-on-the-closure.md)
- [Bounded Lipschitz representatives on Euclidean space](../../Analysis/function-spaces/sobolev-embedding-theorem/lipschitz-representatives-and-gradient-length/bounded-lipschitz-representatives-on-euclidean-space.md)
- [Almost-everywhere differentiability above the Sobolev dimension threshold](../../Analysis/function-spaces/sobolev-embedding-theorem/almost-everywhere-differentiability-above-the-dimension.md): use $p=\infty$ and the continuous cutoff itself as representative.
- [Gradient length from centered oscillations](../../Analysis/function-spaces/sobolev-embedding-theorem/lipschitz-representatives-and-gradient-length/gradient-length-from-centered-oscillations.md): the bound applies to the Euclidean length, not just to each coordinate.
- [Fermat's theorem in normed spaces](../../Analysis/calculus-in-normed-spaces/fermat-rule/is-local-extr-has-fderiv-at-eq-zero.md): the values zero and one are global extrema.
- [Integral of a constant on a set](../integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md)

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026 (PDF of 20 September 2026), [§3.1, Remark 3.9, pp. 67–68](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=70) for the cutoff and estimate; [Theorem 2.36, p. 55](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=58) for the coordinate-line characterization cited there. See also [Theorem 3.28, p. 78](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=81) for derivative identification on the continuous representative, [Theorem 3.31, pp. 79–81](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=82) for bounded Lipschitz functions and [Lemma 3.34, pp. 81–82](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=84) for gradient length.
