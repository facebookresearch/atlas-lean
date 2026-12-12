# Kähler Ricci form and the first Chern class

The Ricci form of a Kähler metric, $\rho(u, v) = \operatorname{Ric}(Ju, v)$, is a closed real $(1, 1)$-form, locally $-i \partial \bar\partial \log \det (h_{j\bar k})$, whose de Rham class is $2\pi c_1(M)$ for every Kähler metric; the Kähler form itself defines the Kähler class $[\omega]$.

Let $(M, J, g)$ be a connected [Kähler manifold](../../../../../AlgebraicGeometry/hodge-theory/kahler-hodge-theory/hermitian-and-kahler-manifolds.md) of complex dimension $n \ge 1$, with Kähler form $\omega(u, v) = g(Ju, v)$, so that $d\omega = 0$; in local holomorphic coordinates $z_1, \dots, z_n$ write $\omega = \frac{i}{2} \sum_{j, k} h_{j\bar k} \, dz_j \wedge d\bar z_k$ with $(h_{j\bar k})$ positive definite Hermitian, as on the linked page.

**Kähler class.** The **Kähler class** of $g$ is the de Rham class $[\omega] \in H^2_{\mathrm{dR}}(M; \mathbb{R})$. When $M$ is compact, $[\omega]$ lies in $H^{1,1}(M; \mathbb{R}) = H^{1,1}(M) \cap H^2(M; \mathbb{R})$ for the Hodge decomposition $H^2(M; \mathbb{C}) = H^{2,0}(M) \oplus H^{1,1}(M) \oplus H^{0,2}(M)$.

**Ricci form.** Let $\operatorname{Ric}$ be the Ricci tensor of the Levi-Civita connection of $g$. Then $\operatorname{Ric}(Ju, Jv) = \operatorname{Ric}(u, v)$ for all tangent vectors $u, v$ at a common point, so the **Ricci form** $\rho(u, v) = \operatorname{Ric}(Ju, v)$ is a real $2$-form of type $(1, 1)$. In local holomorphic coordinates

$$\rho = -i \, \partial \bar\partial \log \det (h_{j\bar k}),$$

which does not depend on the coordinates, because a holomorphic change of coordinates multiplies $\det(h_{j\bar k})$ by $|\det J_f|^2$ for the holomorphic Jacobian determinant $\det J_f$, and $\partial \bar\partial \log |\det J_f|^2 = 0$. In particular $d\rho = 0$, and $g$ is Ricci-flat if and only if $\rho = 0$.

**First Chern class.** Let $c_1(M) \in H^2_{\mathrm{dR}}(M; \mathbb{R})$ be the first Chern class, computed by Chern–Weil theory, of the holomorphic tangent bundle $T^{1,0} M$, a complex vector bundle of rank $n$. Then

$$\Bigl[ \frac{\rho}{2\pi} \Bigr] = c_1(M) \quad \text{in } H^2_{\mathrm{dR}}(M; \mathbb{R}),$$

so the class $[\rho]$ is the same for every Kähler metric on $(M, J)$. If $g'$ is another Kähler metric on $(M, J)$ with local matrix $(h'_{j\bar k})$, then $\rho' - \rho = -i \partial \bar\partial \log \bigl( \det (h'_{j\bar k}) / \det (h_{j\bar k}) \bigr)$, where the ratio of determinants is a positive smooth function on $M$.

## Depends on

- [Hermitian and Kähler manifolds](../../../../../AlgebraicGeometry/hodge-theory/kahler-hodge-theory/hermitian-and-kahler-manifolds.md)
- [Dolbeault complex and cohomology](../../../../../AlgebraicGeometry/hodge-theory/kahler-hodge-theory/dolbeault-complex-and-cohomology.md)
- [Hodge decomposition on compact Kähler manifolds](../../../../../AlgebraicGeometry/hodge-theory/kahler-hodge-theory/hodge-decomposition-on-compact-kahler-manifolds.md)
- [Ricci curvature](../../riemannian-geometry/curvature-of-riemannian-manifolds/ricci.md)
- [De Rham complex and de Rham cohomology](../../differential-topology/compactly-supported-forms-and-duality/de-rham-cohomology/de-rham-complex-and-cohomology.md)
- [Chern classes via Chern–Weil theory](../../vector-bundles/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/chern-classes-via-chern-weil.md)

## Proof depends on

- [Hermitian and Kähler manifolds](../../../../../AlgebraicGeometry/hodge-theory/kahler-hodge-theory/hermitian-and-kahler-manifolds.md)
- [Dolbeault complex and cohomology](../../../../../AlgebraicGeometry/hodge-theory/kahler-hodge-theory/dolbeault-complex-and-cohomology.md)
- [Hodge decomposition on compact Kähler manifolds](../../../../../AlgebraicGeometry/hodge-theory/kahler-hodge-theory/hodge-decomposition-on-compact-kahler-manifolds.md)
- [Ricci curvature](../../riemannian-geometry/curvature-of-riemannian-manifolds/ricci.md)
- [Chern classes via Chern–Weil theory](../../vector-bundles/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/chern-classes-via-chern-weil.md)
- [Curvature two-form and Bianchi identity of a bundle connection](../../vector-bundles/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/curvature-two-form-and-bianchi-identity.md)

## Sources

- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, 2004, §12.9 (complex manifolds) and §31.14 (the Kähler and Ricci-flat geometry of Calabi–Yau spaces).
- D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005, Chapters 3 and 4 (Kähler manifolds and Kähler classes, Chern connections, and the curvature of the canonical bundle).
- A. Moroianu, *Lectures on Kähler Geometry*, London Mathematical Society Student Texts 69, Cambridge University Press, 2007 (the Ricci form, its local expression and its cohomology class).
- A. L. Besse, *Einstein Manifolds*, Ergebnisse der Mathematik und ihrer Grenzgebiete (3) 10, Springer, 1987, Chapter 2 (Kähler manifolds and the Ricci form).
