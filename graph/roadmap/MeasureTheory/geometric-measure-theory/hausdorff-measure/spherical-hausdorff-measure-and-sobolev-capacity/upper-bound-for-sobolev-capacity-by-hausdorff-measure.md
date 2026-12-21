# Upper bound for Sobolev capacity by Hausdorff measure

Let $1<p<n$. There is a constant $C=C(n,p)>0$ such that every subset $E\subseteq\mathbb R^n$ satisfies

$$
\operatorname{Cap}_p(E)\le C\,\mathcal S^{n-p}(E).
$$

The spherical measure on the right uses covers by open balls with cost $r^{n-p}$ for a ball of radius $r$.

Here the inhomogeneous capacity is the infimum of

$$
\int_{\mathbb R^n}\bigl(|u(y)|^p+|\nabla u(y)|^p\bigr)\,dy
$$

over real $u\in W^{1,p}(\mathbb R^n)$ such that $u\ge1$ Lebesgue-almost everywhere on some open set containing $E$. The gradient is weak, its length is Euclidean, and an empty admissible class has infimum $+\infty$.

## Depends on

- [Complete lattice](../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md): capacity is defined by an infimum in the extended nonnegative reals.
- [Spherical Hausdorff measure from ball radii](spherical-hausdorff-measure-from-ball-radii.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Weak derivative](../../../../Analysis/function-spaces/sobolev-embedding-theorem/is-weak-deriv.md)
- [Lebesgue integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Almost everywhere](../../../measures/measures-and-countable-additivity/measures/ae.md)
- [Topological space](../../../../Topology/topological-spaces/topological-space.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)

## Proof depends on

- [Countable subadditivity of a measure](../../../measures/measures-and-countable-additivity/measures/measure-i-union-le.md): once the capacity is known to be an outer measure, its value on a union is bounded by the sum of the ball capacities.
- [Monotonicity of a measure](../../../measures/measures-and-countable-additivity/measures/measure-mono.md): a cover contains $E$, so its capacity bounds that of $E$.

## Expansion

Supply the outer-measure property of the full-energy capacity (Theorem 4.4, pp. 94–95) and the small-ball upper estimate (Lemma 4.11, p. 99) used in Theorem 4.17.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§4.2, Theorem 4.17 and proof, p. 103](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=106); [§4.1, Definition 4.1, p. 92](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95) and [§4.2, Definition 4.15, p. 101](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=104) fix the two conventions.
