# Internal Hom in module categories and Ostrik's algebra reconstruction

Every finite semisimple module category $\mathcal{M}$ over a fusion category $\mathcal{C}$ admits an internal Hom functor $\underline{\mathrm{Hom}} : \mathcal{M}^{\mathrm{op}} \times \mathcal{M} \to \mathcal{C}$, and every indecomposable $\mathcal{M}$ is equivalent to the category of right modules over a separable algebra $A = \underline{\mathrm{Hom}}(M, M)$ in $\mathcal{C}$.

Let $\mathbb{F}$ be an algebraically closed field of characteristic $0$, let $\mathcal{C}$ be a [fusion category over $\mathbb{F}$](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/fusion-category-over-a-field.md), and let $\mathcal{M}$ be a finite semisimple left [$\mathcal{C}$-module category](module-category-over-a-fusion-category.md).

**Theorem (Internal Hom and Ostrik's reconstruction theorem).**

1. For every pair of objects $M, N \in \mathcal{M}$, the contravariant functor $X \mapsto \operatorname{Hom}_{\mathcal{M}}(X \triangleright M, N)$ from $\mathcal{C}^{\mathrm{op}}$ to $\mathrm{Vect}_{\mathbb{F}}$ is representable by an object $\underline{\mathrm{Hom}}(M, N) \in \mathcal{C}$, the **internal Hom**, equipped with natural isomorphisms

$$
\operatorname{Hom}_{\mathcal{C}}(X, \underline{\mathrm{Hom}}(M, N)) \cong \operatorname{Hom}_{\mathcal{M}}(X \triangleright M, N) \qquad (X \in \mathcal{C}).
$$

2. Internal Hom admits an associative composition morphism $\underline{\mathrm{Hom}}(M_2, M_3) \otimes \underline{\mathrm{Hom}}(M_1, M_2) \to \underline{\mathrm{Hom}}(M_1, M_3)$ and a unit $\mathbf{1} \to \underline{\mathrm{Hom}}(M, M)$, making $A = \underline{\mathrm{Hom}}(M, M)$ an associative unital algebra object in $\mathcal{C}$ for every $M \in \mathcal{M}$, and making $\underline{\mathrm{Hom}}(M, N)$ a right $A$-module in $\mathcal{C}$.
3. If $\mathcal{M}$ is indecomposable and $M \in \mathcal{M}$ is any nonzero object, then $A = \underline{\mathrm{Hom}}(M, M)$ is a separable algebra in $\mathcal{C}$ (meaning its multiplication $m : A \otimes A \to A$ splits as an $A$-bimodule morphism), and the functor

$$
\underline{\mathrm{Hom}}(M, -) : \mathcal{M} \xrightarrow{\sim} \mathrm{Mod}_{\mathcal{C}}(A)
$$

is an equivalence of left $\mathcal{C}$-module categories from $\mathcal{M}$ to the category of right $A$-modules in $\mathcal{C}$.

## Depends on

- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/fusion-category-over-a-field.md)
- [Semisimple module category over a fusion category](module-category-over-a-fusion-category.md)

## Proof depends on

- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/fusion-category-over-a-field.md)
- [Semisimple module category over a fusion category](module-category-over-a-fusion-category.md)

## Sources

- [V. Ostrik, *Module categories, weak Hopf algebras and modular invariants*, Transform. Groups 8 (2003), 177–206, Theorem 1 and Section 3.2](https://doi.org/10.1007/s00031-003-0515-6)
- [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and Monographs 205, AMS (2015), Sections 7.9 and 7.10, Theorem 7.10.1](https://doi.org/10.1090/surv/205)
