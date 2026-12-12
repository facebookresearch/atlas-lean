# Compact Calabi–Yau manifolds

A compact Calabi–Yau $n$-fold is a compact connected complex manifold of dimension $n$ that admits Kähler metrics and has holomorphically trivial canonical bundle, equivalently a nowhere-vanishing holomorphic $n$-form; its first Chern class vanishes in real cohomology.

Let $M$ be a compact connected complex manifold of complex dimension $n \ge 1$, with holomorphic cotangent bundle $T^{*1,0} M$ and **canonical bundle** $K_M = \Lambda^n T^{*1,0} M$, the holomorphic line bundle of $(n, 0)$-forms. Write $\mathcal{O}_M$ for the trivial holomorphic line bundle. Then $M$ is a **compact Calabi–Yau $n$-fold** (Calabi–Yau manifold) if

1. $M$ admits a Kähler metric, and
2. $K_M \cong \mathcal{O}_M$ as holomorphic line bundles; equivalently, $M$ carries a holomorphic $n$-form $\Omega$ with $\Omega_x \ne 0$ for every $x \in M$.

Such a form $\Omega$ is unique up to multiplication by a nonzero complex constant, since the quotient of two of them is a holomorphic function on a compact connected manifold.

**First Chern class.** If $M$ is a compact Calabi–Yau $n$-fold, then $c_1(M) = -c_1(K_M) = 0$ in $H^2_{\mathrm{dR}}(M; \mathbb{R})$, so the Ricci form of every Kähler metric on $M$ is exact. Here $c_1(M) = c_1(T^{1,0} M)$, and $c_1(M) = -c_1(K_M)$ holds because the first Chern class of a complex vector bundle equals that of its determinant line bundle (in Chern–Weil terms, $c_1$ is represented by the trace of $\frac{i}{2\pi}$ times the curvature), the determinant of $T^{1,0} M$ is the dual of $K_M$, and dualising a line bundle changes the sign of $c_1$. The converse fails: there are compact Kähler manifolds with $c_1(M) = 0$ in $H^2_{\mathrm{dR}}(M; \mathbb{R})$ whose canonical bundle is not trivial, for example Enriques surfaces, for which $K_M$ is nontrivial but $K_M^{\otimes 2} \cong \mathcal{O}_M$.

## Remarks

Conventions differ in the literature: some authors call $M$ Calabi–Yau when only $c_1(M) = 0$ in real cohomology, and others require in addition that $M$ be simply connected, or that the [holonomy group](../../covariant-derivatives-and-affine-connections/parallel-transport-and-lie-derivatives/holonomy-group-and-restricted-holonomy.md) of a Ricci-flat Kähler metric be all of $\operatorname{SU}(n)$ (Joyce, Chapter 6). The characterisation of Kähler metrics with holonomy in $\operatorname{SU}(n)$ is listed in the expansion of [Yau's theorem](yau-calabi-conjecture-theorem.md).

## Depends on

- [Hermitian and Kähler manifolds](../../../../../AlgebraicGeometry/hodge-theory/kahler-hodge-theory/hermitian-and-kahler-manifolds.md)
- [Dolbeault complex and cohomology](../../../../../AlgebraicGeometry/hodge-theory/kahler-hodge-theory/dolbeault-complex-and-cohomology.md)
- [Kähler Ricci form and the first Chern class](kahler-manifold-and-ricci-form.md)
- [Chern classes via Chern–Weil theory](../../vector-bundles/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/chern-classes-via-chern-weil.md)

## Proof depends on

- [Hermitian and Kähler manifolds](../../../../../AlgebraicGeometry/hodge-theory/kahler-hodge-theory/hermitian-and-kahler-manifolds.md)
- [Kähler Ricci form and the first Chern class](kahler-manifold-and-ricci-form.md)
- [Chern classes via Chern–Weil theory](../../vector-bundles/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/chern-classes-via-chern-weil.md)

## Sources

- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, 2004, §31.14 (Calabi–Yau spaces as the compact six-dimensional factors of string theory).
- P. Candelas, G. T. Horowitz, A. Strominger and E. Witten, "Vacuum configurations for superstrings", *Nuclear Physics B* 258 (1985), 46–74.
- D. D. Joyce, *Compact Manifolds with Special Holonomy*, Oxford Mathematical Monographs, Oxford University Press, 2000, Chapter 6 (Calabi–Yau manifolds).
- M. Gross, D. Huybrechts and D. Joyce, *Calabi–Yau Manifolds and Related Geometries*, Universitext, Springer, 2003 (definitions of Calabi–Yau manifolds).
- W. P. Barth, K. Hulek, C. A. M. Peters and A. Van de Ven, *Compact Complex Surfaces*, 2nd ed., Ergebnisse der Mathematik und ihrer Grenzgebiete (3) 4, Springer, 2004 (Enriques surfaces).
