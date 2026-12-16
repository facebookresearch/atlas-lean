# Second variation of energy and the index form

For a proper smooth variation of a geodesic $\gamma : [a, b] \to M$ in a Riemannian manifold $(M, g)$ with variation vector field $V$, the second derivative of the energy functional is given by the symmetric bilinear index form $I(V, V)$ involving covariant speed and Riemann curvature.

Let $(M, g)$ be a smooth finite-dimensional Riemannian manifold without boundary, and let $\gamma : [a, b] \to M$ ($a < b$) be a smooth geodesic. Let $\Gamma : (-\varepsilon, \varepsilon) \times [a, b] \to M$ be a smooth proper variation of $\gamma$ (so $\Gamma(0, t) = \gamma(t)$, $\Gamma(s, a) = \gamma(a)$, and $\Gamma(s, b) = \gamma(b)$ for all $s$), with variation vector field $V(t) = \partial_s \Gamma(0, t)$ vanishing at $a$ and $b$.

For the energy functional $E(c) = \frac{1}{2}\int_a^b \|\dot c(t)\|^2\,dt$, the first variation vanishes and the second variation satisfies

$$\left.\frac{d^2}{ds^2}\right|_{s=0} E(\Gamma(s, \cdot)) = I(V, V),$$

where the **index form** on piecewise-smooth vector fields $V, W$ along $\gamma$ is

$$I(V, W) = \int_a^b \left(\langle D_t V, D_t W \rangle - \langle R(V, \dot\gamma)\dot\gamma, W \rangle\right) dt.$$

Here $R$ uses the sign convention

$$R(X, Y)Z = \nabla_X \nabla_Y Z - \nabla_Y \nabla_X Z - \nabla_{[X, Y]} Z, \qquad \langle R(V, \dot\gamma)\dot\gamma, V \rangle = K(V, \dot\gamma)|V \wedge \dot\gamma|^2,$$

which is positive on round spheres (giving $I(V, V) = \int_a^b (|D_t V|^2 - |V|^2)\,dt$ on unit normal variations of $S^n(1)$; under do Carmo's opposite curvature sign convention the curvature term reads $-\langle R(\dot\gamma, V)\dot\gamma, W \rangle$). For a unit-speed geodesic and normal variation $V \perp \dot\gamma$, the second variation of arc length $L(\Gamma(s, \cdot))$ also equals $I(V, V)$.

## Depends on

- [Riemann curvature endomorphism](../../curvature-of-riemannian-manifolds/riemann-curvature.md)
- [Sectional curvature](../../curvature-of-riemannian-manifolds/sectional-curvature.md)
- [Jacobi fields along a geodesic](../../covariant-derivatives-along-curves-jacobi-fields/is-jacobi-field.md)

## Proof depends on

- [Fundamental theorem of Riemannian geometry (Levi-Civita)](../../levi-civita-connection/levi-civita-exists-unique.md)
- [Riemann curvature endomorphism](../../curvature-of-riemannian-manifolds/riemann-curvature.md)
- [Jacobi fields along a geodesic](../../covariant-derivatives-along-curves-jacobi-fields/is-jacobi-field.md)

## Sources

- J. M. Lee, [*Introduction to Riemannian Manifolds*](https://doi.org/10.1007/978-3-319-91755-9), 2nd ed., Springer GTM 176, 2018, Ch. 10, Theorem 10.22, pp. 308–312.
- M. P. do Carmo, [*Riemannian Geometry*](https://doi.org/10.1007/978-1-4757-2201-7), Birkhäuser, 1992, Ch. 9, Theorem 2.5, pp. 195–200.
