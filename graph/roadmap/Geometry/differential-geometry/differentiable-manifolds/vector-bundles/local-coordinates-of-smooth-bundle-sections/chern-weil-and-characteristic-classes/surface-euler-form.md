# Euler form and Gaussian curvature of a surface

Let $(M,g)$ be a smooth oriented Riemannian surface without boundary, $R$ the curvature of its Levi-Civita connection and $K$ the sectional curvature of the tangent plane. Write $dA$ for the oriented Riemannian area form: $dA(e_1,e_2)=1$ on each positively oriented orthonormal frame $(e_1,e_2)$.

Use the curvature matrix $\Omega_{ij}(u,v)=g(R(u,v)e_j,e_i)$ for tangent vectors $u,v$, and normalize the Pfaffian of a skew $2\times 2$ matrix to be its upper right entry. The Euler form satisfies the pointwise identity

$$
\operatorname{Pf}\!\left(\frac{\Omega}{2\pi}\right)=\frac{K}{2\pi}\,dA.
$$

## Depends on

- [Smooth orientation](../../../differential-forms-and-integration/orientations-of-manifolds/is-smooth-orientation.md)
- [Smooth local frames](../../smooth-sections-and-local-frames/smooth-section-of-a-vector-bundle/local-frame-on-a-set.md)
- [Levi-Civita connection](../../../riemannian-geometry/levi-civita-connection/levi-civita-exists-unique.md)
- [Riemann curvature endomorphism](../../../riemannian-geometry/curvature-of-riemannian-manifolds/riemann-curvature.md)
- [Sectional curvature](../../../riemannian-geometry/curvature-of-riemannian-manifolds/sectional-curvature.md)
- [Curvature two-form in a local frame](curvature-two-form-and-bianchi-identity.md)
- [Euler form and Pfaffian](euler-class-and-pfaffian.md)
- [Oriented area and the volume form](../../../../../../Analysis/hilbert-spaces/oriented-area-as-a-volume-form/signed-area-equals-evaluation-of-the-volume-form.md)

## Proof depends on

- [Sectional curvature of an orthonormal pair](../../../riemannian-geometry/curvature-of-riemannian-manifolds/sectional-curvature-of-orthonormal.md)
- [Pfaffian normalization](euler-class-and-pfaffian.md)

## Sources

- Liviu I. Nicolaescu, [*Lectures on the Geometry of Manifolds*](https://academicweb.nd.edu/~lnicolae/Lectures.pdf), 21 February 2026 version, Proposition 2.2.59, p. 63, Example 2.2.63, p. 64, and Example 4.2.14, pp. 172–173. The source writes $\operatorname{Pf}_g(-R)$ with $\operatorname{Pf}_g$ taking the lower left entry in dimension two.
