# Sobolev capacity at a fixed covering scale

Let $n$ be a positive integer and $1<p<n$. There is a finite constant $C=C(n,p)>0$ such that for every $E\subseteq\mathbb R^n$ and every $0<\delta\le 1$,

$$
\operatorname{Cap}_p(E)\le C\,\mathcal S^{n-p}_\delta(E).
$$

Here $\mathcal S^{n-p}_\delta(E)$ is the infimum of $\sum_i r_i^{n-p}$ over countable covers of $E$ by open Euclidean balls of radii $0<r_i\le\delta$. No disjointness is required. The constant is independent of the cover and of $\delta$.

The capacity is the infimum of $\int_{\mathbb R^n} (|u|^p+|\nabla u|^p)\,dx$ over real $u\in W^{1,p}(\mathbb R^n)$ that are at least one Lebesgue-almost everywhere on an open neighbourhood of $E$. The weak gradient has Euclidean norm. Both infima take values in $[0,\infty]$, with empty infimum $+\infty$.

## Depends on

- [Inhomogeneous Sobolev capacity](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/sobolev-capacity/inhomogeneous-sobolev-capacity.md): the infimum uses both the function and its weak gradient, with no measurability condition on the set.
- [Spherical Hausdorff measure from ball radii](spherical-hausdorff-measure-from-ball-radii.md): the scale parameter bounds the radius, not the diameter.

## Proof depends on

- [Sobolev capacity is an outer measure](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/sobolev-capacity/sobolev-capacity-is-an-outer-measure.md): the outer measure here is the full-energy capacity on arbitrary subsets.
- [Monotonicity of a measure](../../../measures/measures-and-countable-additivity/measures/measure-mono.md): compare the covered set with the union of the balls.
- [Countable subadditivity of a measure](../../../measures/measures-and-countable-additivity/measures/measure-i-union-le.md): bound the capacity of the union without assuming disjointness.
- [Power bound for the Sobolev capacity of a ball](../../../../Analysis/potential-theory/capacity-and-asymmetry/inhomogeneous-sobolev-capacity-balls-and-points/power-bound-for-the-sobolev-capacity-of-a-ball.md): the same constant applies to all centers and all radii up to one.
- [Complete lattice](../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md): take the infimum of the covering costs in the extended nonnegative reals.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§4.2, proof of Theorem 4.17, p. 103](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=106), the fixed-scale inequality in the last display. The restriction $\delta\le 1$ matches the radius range in [§4.2, Lemma 4.11, p. 99](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=102). The outer measure property is [§4.1, Theorem 4.4, pp. 94–95](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=97).
- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§4.1, Definition 4.1, p. 92](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95) for the full energy and admissible functions, and [§4.2, Definition 4.15, p. 101](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=104) for the covering cost and the supremum over scales.
