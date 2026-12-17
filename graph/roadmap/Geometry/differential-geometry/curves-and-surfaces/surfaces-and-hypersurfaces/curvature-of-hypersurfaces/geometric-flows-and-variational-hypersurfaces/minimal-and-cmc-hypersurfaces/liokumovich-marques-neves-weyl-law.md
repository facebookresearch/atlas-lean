# Liokumovich–Marques–Neves Weyl law for the volume spectrum

The Almgren–Pitts volume spectrum $\{\omega_p(M, g)\}_{p \ge 1}$ of any compact Riemannian $(n + 1)$-manifold obeys a universal Weyl-type asymptotic law $\lim_{p \to \infty} \omega_p(M, g)\,p^{-1/(n+1)} = a(n)\operatorname{Vol}(M, g)^{n/(n+1)}$, with a dimensional constant $a(n) > 0$ independent of the manifold and metric.

Let $n \ge 1$. There exists a universal dimensional constant $a(n) > 0$ depending only on $n$ such that for every compact smooth Riemannian $(n + 1)$-dimensional manifold $(M^{n+1}, g)$ (without boundary, or with smooth boundary using relative cycles $\mathcal{Z}_n(M, \partial M; \mathbb{Z}_2)$), the Almgren–Pitts volume spectrum $\{\omega_p(M, g)\}_{p \ge 1}$ satisfies

$$\lim_{p \to \infty} \omega_p(M, g)\, p^{-\frac{1}{n + 1}} = a(n)\,\operatorname{Vol}(M, g)^{\frac{n}{n + 1}}.$$

Both sides are homogeneous of degree $n$ under metric rescaling $g \mapsto \lambda^2 g$ ($\lambda > 0$). This theorem resolves Gromov's conjecture that the volume spectrum behaves asymptotically like a nonlinear analogue of the Laplace–Beltrami eigenvalue Weyl law.

## Depends on

- [Almgren–Pitts min-max theory and the volume spectrum](almgren-pitts-min-max-theory.md)
- [Riemannian volume](../../../../../differentiable-manifolds/riemannian-geometry/riemannian-volume/riemannian-volume.md)

## Proof depends on

- [Almgren–Pitts min-max theory and the volume spectrum](almgren-pitts-min-max-theory.md)
- [Riemannian volume](../../../../../differentiable-manifolds/riemannian-geometry/riemannian-volume/riemannian-volume.md)

## Expansion

A complete expansion should decompose the proof into:

1. Gromov–Guth two-sided sublinear bounds $c_1(M, g) p^{1/(n+1)} \le \omega_p(M, g) \le c_2(M, g) p^{1/(n+1)}$ using zero sets of real polynomials of degree $d$ and the Lusternik–Schnirelmann inequality.
2. Superadditivity of $\omega_p$ on pairwise disjoint open Lipschitz domains $\Omega_1, \dots, \Omega_k \subset M$ and subadditivity under cube decompositions up to controlled boundary-area error.
3. Existence of the universal Euclidean cube constant $a(n) = \lim_{p \to \infty} \omega_p([0, 1]^{n+1}, g_{\mathrm{eucl}})\,p^{-1/(n+1)} \in (0, \infty)$ via dyadic subdivision of the unit cube.
4. Bi-Lipschitz approximation of an arbitrary compact Riemannian manifold $(M^{n+1}, g)$ by small Euclidean cubes transferring the constant $a(n)$ to $(M^{n+1}, g)$.

## Sources

- Y. Liokumovich, F. C. Marques, and A. Neves, [*Weyl law for the volume spectrum*](https://doi.org/10.4007/annals.2018.187.3.7), Ann. of Math. (2) 187 (2018), 933–961, Theorem 1.1.
- L. Guth, [*Minimax problems related to cup powers and Steenrod squares*](https://doi.org/10.1007/s00039-009-0710-2), Geom. Funct. Anal. 18 (2009), 1917–1987, §1.
