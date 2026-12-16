# Wedge duality from a finite smooth cover

On an oriented manifold, one compactly supported factor suffices to integrate a wedge product. The ordinary factor restricts to open sets; the compact factor extends from them by zero. These opposite directions explain why the two cohomologies pair. Write $H^k$ and $H_c^k$ for ordinary and compactly supported real de Rham cohomology on smooth Hausdorff second-countable manifolds without boundary, of dimension $n\ge1$.

## Expansion

- Prove that for $0\le k\le n$, closed $k$-form $\alpha$ and compactly supported closed $(n-k)$-form $\beta$ on oriented $M$ of dimension $n\ge1$, the integral over $M$ of $(\alpha+d\alpha')\wedge(\beta+d\beta')$ equals the integral of $\alpha\wedge\beta$ when $\beta'$ has compact support (Paulin, 2006–07, §6.5, proof of Th. 6.51, p. 266).
- Prove that for $0\le k\le n$, closed $k$-form $\alpha$ on $M$ and compactly supported closed $(n-k)$-form $b$ on $A$, with $A\subset M$ oriented open of dimension $n\ge1$ with induced orientation, the integral over $A$ of the restriction of $\alpha$ wedged with $b$ equals the integral over $M$ of $\alpha$ wedged with the extension of $b$ by zero (stated without proof in Paulin, 2006–07, §6.5, proof of Th. 6.51).
- Prove that for $0\le k\le n$, oriented $M=U\cup V$ of dimension $n\ge1$ with $O=U\cap V$, closed $(k-1)$-form $\theta$ on $O$ and compactly supported closed $(n-k)$-form $\gamma$ on $M$, the integral over $M$ of the ordinary connecting class wedged with $\gamma$ equals $(-1)^k$ times the integral over $O$ of $\theta$ wedged with the compact connecting class (not covered in Paulin, 2006–07, §6.5, proof of Th. 6.51).
- Prove that on oriented $M$ of dimension $n\ge1$, the integral over $M$ of the exterior derivative of a compactly supported $(n-1)$-form is zero (Paulin, 2006–07, Cor. 6.41, p. 258).
- Prove that for nonempty connected oriented $M$ of dimension $n\ge1$, integration induces an isomorphism $H_c^n(M)\cong\mathbb{R}$ (used without proof in Paulin, 2006–07, §6.5, remark after 6.54, citing Godbillon, Éléments de topologie algébrique, 1971).
- Prove that for $n\ge1$, $H_c^n(\varnothing)=0$ (not covered in Paulin, 2006–07, §6.5).
- Prove that for $n\ge1$, integration from $H_c^n(\varnothing)$ to $\mathbb{R}$ is not onto (not covered in Paulin, 2006–07, §6.5).

## Depends on

- [Proper pullback, extension by zero and the compact connecting map](proper-pullback-and-gluing-by-zero.md)
- [The compact Euclidean class measured by its integral](line-integration-and-local-classes.md)

## Proof depends on

- [Radial homotopy on a star-shaped open set](../../../../../Analysis/real-functions/multivariable-calculus/radial-homotopy-on-a-star-shaped-open.md), for ordinary cohomology on the whole Euclidean model.
- [Exactness of dual maps over a field](../../../../../LinearAlgebra/not-yet-classified/exact-dual-map-of-exact.md)
- [Existence of subordinate smooth partitions of unity](../../smooth-bump-functions-and-partitions-of-unity/partition-of-unity-existence.md)
- [The five lemma for exact rows of groups](../../../../../Algebra/not-yet-classified/exactness-transport/original-grp-cat-five-lemma.md), applied to the underlying additive groups of the two cohomology sequences.
- [Finite-dimensional cohomology from a finite good cover](finite-good-cover-finite-cohomology.md)
- [Poincaré duality in de Rham cohomology](de-rham-cohomology/de-rham-poincare-duality.md)
- [Vanishing top compact cohomology in the nonorientable case](nonorientable-vanishing-top-compact-cohomology.md)
- [Mayer–Vietoris sequences for de Rham cohomology](de-rham-cohomology/mayer-vietoris-for-de-rham-cohomology.md)

## Sources

- Frédéric Paulin, [*Géométrie différentielle élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf), ENS, 2006–07, pp. 236–237 (Euclidean ordinary cohomology and Th. 6.19 on ordinary Mayer–Vietoris), p. 258 (Cor. 6.41 on compactly supported exact top forms), and §6.5, Prop. 6.50, Th. 6.51 and consequences 6.52–6.55, pp. 265–268. The finite-cover statement here uses smooth Euclidean intersections, rather than passing from a homeomorphism to a smooth computation. The sign above comes from integration by parts with the indicated wedge order; the diagram on p. 267 does not display it.
- Frédéric Paulin, [*Variétés différentielles et formes différentielles*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/polyPaulin2018.pdf), Paris-Saclay, 2018–19, §4.5, Th. 4.51 and Prop. 4.55, pp. 124–126.
- Lorenzo Sadun, [*Notes on Differential Forms*](https://arxiv.org/pdf/1604.07862v1), ch. 6, §§2–3, pp. 52–55: comparison of bumps along overlapping charts in the compact case and a sketch of the duality argument. In the top-degree argument above compactness is needed only for the support being split.
- Tau Ceti Project, [differential geometry roadmap](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/DifferentialGeometry/README.md), §§7.3–7.4 and 9.1–9.3, especially the coordinate-ball and orientation-cover arguments of §9.2.
