# Fusion 2-categories and condensation defects

A fusion $2$-category over $\mathbb{C}$ is a finite semisimple rigid monoidal $2$-category with simple monoidal unit, capturing topological surface and line defects together with condensation defects produced by higher gauging on submanifolds.

A **fusion $2$-category** $\mathfrak{C}$ over $\mathbb{C}$ (in the sense of Douglas–Reutter, Johnson-Freyd, and Décoppet) is a $\mathbb{C}$-linear monoidal [bicategory](../../../CategoryTheory/higher-categories/development-route/bicategories-and-two-cells.md) satisfying:

1. **Local finite semisimplicity and condensation completeness:** Each Hom-category $\operatorname{Hom}_{\mathfrak{C}}(X, Y)$ is a finite semisimple $\mathbb{C}$-linear abelian category, $\mathfrak{C}$ has additive direct sums and is **condensation-complete** (every condensation monad, equivalently every separable algebra inside an endomorphism category $\operatorname{End}_{\mathfrak{C}}(X)$, splits into a subobject of $X$);
2. **Finiteness and simplicity of the unit:** $\mathfrak{C}$ has finitely many equivalence classes of simple objects (Décoppet, Definition 1.1.4), and the monoidal unit $I$ is simple (Décoppet, Definition 1.2.1; its endomorphism category $\operatorname{End}_{\mathfrak{C}}(I)$ is a braided fusion $1$-category by Example 1.2.3, reducing to $\mathrm{Vec}_{\mathbb{C}}$ in the bosonic strongly fusion case and $\mathrm{Vec}_{\mathbb{C}}$ or $\mathrm{sVec}_{\mathbb{C}}$ in the strongly fusion case of Definition 1.2.5);
3. **Rigidity:** Every $1$-morphism admits left and right adjoints, and every object $X \in \mathfrak{C}$ admits left and right duals $X^\#, {}^\# X$ in the monoidal $2$-category.

Every finite group $G$ yields the canonical fusion $2$-categories $2\mathrm{Vec}_G^\pi$ (with $4$-cocycle anomaly $[\pi] \in H^4(G, U(1))$) and $2\mathrm{Rep}(G) \simeq \mathrm{Mod}(\mathrm{Rep}(G))$ (the fusion $2$-category of finite semisimple $\mathrm{Rep}(G)$-module categories under relative Deligne tensor product). More generally, any **braided** [fusion $1$-category](../../../CategoryTheory/monoidal-categories/fusion-categories/fusion-category-over-a-field.md) $\mathcal{B}$ defines the condensation-complete fusion $2$-category $\mathrm{Mod}(\mathcal{B})$ of finite semisimple $\mathcal{B}$-module categories under $\boxtimes_{\mathcal{B}}$ (whereas for a non-braided fusion $1$-category $\mathcal{C}$, $\mathrm{Mod}(\mathcal{C})$ is a finite semisimple $2$-category without a canonical monoidal product).

In quantum field theories of spacetime dimension $d \ge 3$, a **condensation defect** on a $p$-dimensional submanifold $M_p$ ($p \ge 2$) is a non-invertible topological operator obtained by **higher gauging**: summing over a mesh of a separable algebra of lower-dimensional topological defects restricted to $M_p$. Condensation completeness of $\mathfrak{C}$ captures closure of the symmetry structure under inserting all condensation defects.

## Depends on

- [Bicategory](../../../CategoryTheory/higher-categories/development-route/bicategories-and-two-cells.md)
- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/fusion-categories/fusion-category-over-a-field.md)
- [Semisimple module category over a fusion category](../module-categories-and-morita-equivalence/module-category-over-a-fusion-category.md)
- [Generalized gauging of categorical symmetries via Frobenius algebras](gauging-categorical-symmetries-frobenius-algebras.md)

## Proof depends on

- [Bicategory](../../../CategoryTheory/higher-categories/development-route/bicategories-and-two-cells.md)
- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/fusion-categories/fusion-category-over-a-field.md)
- [Semisimple module category over a fusion category](../module-categories-and-morita-equivalence/module-category-over-a-fusion-category.md)
- [Generalized gauging of categorical symmetries via Frobenius algebras](gauging-categorical-symmetries-frobenius-algebras.md)

## Sources

- [T. Johnson-Freyd, *On the classification of topological orders*, Commun. Math. Phys. 393 (2022), 989–1033, Section 2](https://doi.org/10.1007/s00220-022-04380-3)
- [K. Roumpedakis, S. Seifnashri, S.-H. Shao, *Higher gauging and non-invertible condensation defects*, Commun. Math. Phys. 401 (2023), 3043–3107, Sections 2 and 3](https://doi.org/10.1007/s00220-023-04706-9)
- [T. D. Décoppet, *Drinfeld centers and Morita equivalence classes of fusion 2-categories*, Compositio Math. 161 (2025), 305–340, Definitions 1.1.4, 1.2.1, and 1.2.5, and Example 1.2.3](https://doi.org/10.1112/s0010437x24007553)
