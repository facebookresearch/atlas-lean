# Kelvin modes of a homogeneous incompressible star

Let a nonrotating, nonmagnetic fluid sphere of mass $M>0$ and radius $R>0$ be in hydrostatic equilibrium in vacuum under its own gravity. Write $r=|x|$ for $x\in\mathbb R^3$ and $G>0$ for Newton's constant. The constant interior density and equilibrium pressure are

$$
\rho=\frac{3M}{4\pi R^3},\qquad p(r)=\frac{3GM^2}{8\pi R^6}(R^2-r^2).
$$

For integer $\ell\ge1$ take a nonzero spherical harmonic $Y$ of degree $\ell$ on the unit sphere. Thus $U(x)=r^\ell Y(x/r)$ extends to a homogeneous harmonic polynomial. Consider the displacement $\xi=\nabla U$ with time factor $e^{-i\omega t}$, $\omega\in\mathbb C$. Let $P$ be the Eulerian pressure amplitude and $\phi$ the gravitational potential amplitude. The incompressible mode equations inside are

$$
\nabla\cdot\xi=0,\qquad -\rho\omega^2\xi=-\rho\nabla\phi-\nabla P.
$$

Require $\phi$ to be harmonic on either side of the surface, regular at the centre, continuous across the surface, decaying at infinity and of angular form $Y$. Use the interior trace for $P$ at the surface. Write $[f]=f(R^+)-f(R^-)$ at fixed angle and $\xi_r=\xi\cdot x/r$. The gravitational matching and free-surface conditions at $r=R$ are

$$
[\phi]=0,\qquad [\partial_r\phi]=4\pi G\rho\,\xi_r,\qquad P+p'(R^-)\xi_r=0.
$$

**Theorem.** These equations and surface conditions are satisfied exactly for

$$
\begin{aligned}
\omega^2&=\frac{2\ell(\ell-1)}{2\ell+1}\frac{GM}{R^3},
& A&=-\frac{3\ell}{2\ell+1}\frac{GM}{R^3},\\
\phi(x)&=\begin{cases}
A U(x),&r\le R,\\
A R^{2\ell+1} r^{-\ell-1}Y(x/r),&r>R,
\end{cases}
& P(x)&=\rho(\omega^2-A)U(x)\quad(r<R).
\end{aligned}
$$

Degree one gives a rigid translation of zero frequency; the degrees $\ell\ge2$ give oscillatory fundamental modes. The degree-zero solid harmonic has zero displacement.

## Depends on

- [Lagrangian displacement](lagrangian-displacement.md) — the relation between Eulerian and Lagrangian pressure at the surface.
- [Spatial gradient](../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md) — the potential displacement, componentwise for complex amplitudes.
- [Divergence](../../../Analysis/partial-differential-equations/singularity-formation-for-the-euler-equations/div.md) — the incompressibility constraint.
- [Euclidean Laplacian](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md) — harmonicity of the potentials.
- [Complex exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md) — the mode convention.

## Proof depends on

- [Radial and angular parts of the Laplacian](../../../Analysis/potential-theory/fundamental-solutions-of-the-laplacian/euclidean-laplacian-in-curvilinear-coordinates/radial-and-unit-sphere-parts-of-the-euclidean-laplacian.md) — harmonicity in spherical coordinates.
- [Decaying radial branch of a spherical harmonic](../../../Analysis/harmonic-analysis/spherical-harmonics/decaying-radial-branch-of-a-spherical-harmonic.md) — the exterior harmonic field.
- [Chain rule](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md) — radial derivatives along rays.
- [Mean value theorem](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md) — constancy of a function with vanishing derivative along a segment.

## Sources

- [G. I. Ogilvie, *Astrophysical fluid dynamics*, J. Plasma Phys. 82 (2016), 205820301, accepted manuscript, §11.3 (11.27)–(11.38) and the paragraph following (11.38), pp. 64–65][ogilvie2016afd]. The frequency uses the final expression in (11.38).

[ogilvie2016afd]: https://arxiv.org/abs/1604.03835v1
