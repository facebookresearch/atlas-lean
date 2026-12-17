# Compact Calabi–Yau manifolds

A compact Calabi–Yau $n$-fold is a compact connected complex manifold of dimension $n$ that admits Kähler metrics and has holomorphically trivial canonical bundle, equivalently a nowhere-vanishing holomorphic $n$-form; its first Chern class vanishes in real cohomology.

Let $M$ be a compact connected complex manifold of complex dimension $n \ge 1$, with holomorphic cotangent bundle $T^{*1,0} M$ and **canonical bundle** $K_M = \Lambda^n T^{*1,0} M$, the holomorphic line bundle of $(n, 0)$-forms. Write $\mathcal{O}_M$ for the trivial holomorphic line bundle. Then $M$ is a **compact Calabi–Yau $n$-fold** (Calabi–Yau manifold) if

1. $M$ admits a Kähler metric, and
2. $K_M \cong \mathcal{O}_M$ as holomorphic line bundles; equivalently, $M$ carries a holomorphic $n$-form $\Omega$ with $\Omega_x \ne 0$ for every $x \in M$.

Such a form $\Omega$ is unique up to multiplication by a nonzero complex constant.

**First Chern class.** If $M$ is a compact Calabi–Yau $n$-fold, then $c_1(M) = -c_1(K_M) = 0$ in $H^2_{\mathrm{dR}}(M; \mathbb{R})$, so the Ricci form of every Kähler metric on $M$ is exact. Here $c_1(M) = c_1(T^{1,0} M) = -c_1(K_M)$. The converse fails: there are compact Kähler manifolds with $c_1(M) = 0$ in $H^2_{\mathrm{dR}}(M; \mathbb{R})$ whose canonical bundle is not trivial, for example Enriques surfaces, for which $K_M$ is nontrivial but $K_M^{\otimes 2} \cong \mathcal{O}_M$.

## Remarks

The source's claims beyond the statement above. Joyce ([arXiv:math/0108088v1](https://arxiv.org/abs/math/0108088v1), §4.5, Definition 4.3 and remarks on p. 15) notes that definitions of Calabi–Yau manifolds vary in the literature, with some authors defining them via [holonomy group](../../vector-bundles/covariant-derivatives-and-affine-connections/parallel-transport-and-lie-derivatives/holonomy-group-and-restricted-holonomy.md) $\operatorname{SU}(n)$ and/or including a chosen holomorphic volume form $\Omega$, while others require $c_1(M) = 0$ in real cohomology or simple connectedness.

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

- D. D. Joyce, "Lectures on Calabi–Yau and special Lagrangian geometry" ([arXiv:math/0108088v1](https://arxiv.org/abs/math/0108088v1)), §4.5, Definition 4.3, Lemma 4.4, and Proposition 4.5, pp. 14–15.
- A. Moroianu, *Lectures on Kähler Geometry*, London Mathematical Society Student Texts 69, Cambridge University Press, 2007 ([arXiv:math/0402223v1](https://arxiv.org/abs/math/0402223v1)), §15 (Theorem 15.7) and §17 (Theorem 17.4).
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, 2004, §31.14 (not read; unverified).
