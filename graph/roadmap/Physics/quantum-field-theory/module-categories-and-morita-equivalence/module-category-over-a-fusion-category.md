# Semisimple module category over a fusion category

A finite semisimple left module category over a fusion category $\mathcal{C}$ is a finite semisimple $\mathbb{F}$-linear abelian category $\mathcal{M}$ equipped with a bilinear action bifunctor $\triangleright : \mathcal{C} \times \mathcal{M} \to \mathcal{M}$ and coherent associativity and unit isomorphisms.

Let $\mathbb{F}$ be an algebraically closed field and let $\mathcal{C}$ be a [fusion category over $\mathbb{F}$](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/fusion-category-over-a-field.md) with associator $\alpha$, left unitor $\lambda$, and right unitor $\rho$. A **finite semisimple left $\mathcal{C}$-module category** is an $\mathbb{F}$-linear abelian [semisimple category](../../../CategoryTheory/additive-and-abelian-categories/semisimple-objects-and-categories/a-category-c-is-called-semisimple-is-eve.md) $\mathcal{M}$ with finitely many isomorphism classes of simple objects and finite-dimensional Hom spaces over $\mathbb{F}$, equipped with:

1. an $\mathbb{F}$-bilinear bifunctor $\triangleright : \mathcal{C} \times \mathcal{M} \to \mathcal{M}$;
2. a natural **module associativity isomorphism** $m_{X,Y,M} : (X \otimes Y) \triangleright M \xrightarrow{\sim} X \triangleright (Y \triangleright M)$ for $X, Y \in \mathcal{C}$ and $M \in \mathcal{M}$;
3. a natural **module unit isomorphism** $\ell_M : \mathbf{1} \triangleright M \xrightarrow{\sim} M$,

satisfying the module pentagon and triangle coherence diagrams: for all $X, Y, Z \in \mathcal{C}$ and $M \in \mathcal{M}$,

$$
(\mathrm{id}_X \triangleright m_{Y,Z,M}) \circ m_{X, Y \otimes Z, M} \circ (\alpha_{X,Y,Z} \triangleright \mathrm{id}_M) = m_{X,Y, Z \triangleright M} \circ m_{X \otimes Y, Z, M},
$$

$$
(\mathrm{id}_X \triangleright \ell_M) \circ m_{X, \mathbf{1}, M} = \rho_X \triangleright \mathrm{id}_M.
$$

A nonzero module category $\mathcal{M}$ is **indecomposable** if it is not equivalent to a direct sum $\mathcal{M}_1 \oplus \mathcal{M}_2$ of two nonzero $\mathcal{C}$-module subcategories. Every fusion category $\mathcal{C}$ acts on itself by $\otimes$ to form the **regular module category**, which is indecomposable. A **module functor** $(F, s) : \mathcal{M} \to \mathcal{N}$ consists of an $\mathbb{F}$-linear functor $F$ with natural isomorphisms $s_{X,M} : F(X \triangleright M) \xrightarrow{\sim} X \triangleright F(M)$ compatible with $m$ and $\ell$.

## Depends on

- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/fusion-category-over-a-field.md)
- [Semisimple category](../../../CategoryTheory/additive-and-abelian-categories/semisimple-objects-and-categories/a-category-c-is-called-semisimple-is-eve.md)

## Proof depends on

- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/fusion-category-over-a-field.md)
- [Semisimple category](../../../CategoryTheory/additive-and-abelian-categories/semisimple-objects-and-categories/a-category-c-is-called-semisimple-is-eve.md)

## Sources

- [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and Monographs 205, AMS (2015), Chapter 7, Sections 7.1–7.3](https://doi.org/10.1090/surv/205)
- [V. Ostrik, *Module categories, weak Hopf algebras and modular invariants*, Transform. Groups 8 (2003), 177–206, Section 2](https://doi.org/10.1007/s00031-003-0515-6)
