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

- [Inhomogeneous Sobolev capacity](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/sobolev-capacity/inhomogeneous-sobolev-capacity.md): the infimum uses both the function and its weak gradient, with no measurability condition on the set.
- [Spherical Hausdorff measure from ball radii](spherical-hausdorff-measure-from-ball-radii.md): the scale parameter bounds the radius, not the diameter.

## Proof depends on

- [Sobolev capacity at a fixed covering scale](sobolev-capacity-at-a-fixed-covering-scale.md): the comparison with the covering infimum holds, in particular, at scale one.
- [Complete lattice](../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md): the supremum defining the spherical measure bounds the value at any positive scale.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§4.2, Theorem 4.17 and proof, p. 103](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=106) for the estimate on every subset of Euclidean space.
- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§4.1, Definition 4.1, p. 92](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95) for the full energy and admissible functions, and [§4.2, Definition 4.15, p. 101](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=104) for the covering cost and the supremum over scales.
