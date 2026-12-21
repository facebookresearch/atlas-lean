# Dual fusion category of a module category

For an indecomposable finite semisimple module category $\mathcal{M}$ over a fusion category $\mathcal{C}$, the dual category $\mathcal{C}^*_{\mathcal{M}} = \mathrm{Fun}_{\mathcal{C}}(\mathcal{M}, \mathcal{M})^{\mathrm{rev}}$ of $\mathcal{C}$-module endofunctors is a fusion category of equal Frobenius–Perron dimension.

Let $\mathbb{F}$ be an algebraically closed field of characteristic $0$, let $\mathcal{C}$ be a [fusion category over $\mathbb{F}$](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/fusion-category-over-a-field.md), and let $\mathcal{M}$ be an indecomposable finite semisimple left [$\mathcal{C}$-module category](module-category-over-a-fusion-category.md).

The **dual fusion category** of $\mathcal{C}$ with respect to $\mathcal{M}$ is the category

$$
\mathcal{C}^*_{\mathcal{M}} = \mathrm{Fun}_{\mathcal{C}}(\mathcal{M}, \mathcal{M})^{\mathrm{rev}}
$$

whose objects are $\mathbb{F}$-linear $\mathcal{C}$-module endofunctors $(F, s) : \mathcal{M} \to \mathcal{M}$, whose morphisms are $\mathcal{C}$-module natural transformations, and whose tensor product is opposite composition $F \otimes^{\mathrm{rev}} G = G \circ F$ (with monoidal unit $\mathrm{Id}_{\mathcal{M}}$). Under [Ostrik's algebra reconstruction](module-internal-hom-and-ostrik-reconstruction.md) $\mathcal{M} \simeq \mathrm{Mod}_{\mathcal{C}}(A)$ for a separable algebra $A \in \mathcal{C}$, there is a monoidal equivalence

$$
\mathcal{C}^*_{\mathcal{M}} \simeq ({}_A \mathcal{C}_A, \otimes_A, A)
$$

with the category of $A$-bimodules in $\mathcal{C}$. Over $\mathbb{C}$, $\mathcal{C}^*_{\mathcal{M}}$ is again a fusion category satisfying $\operatorname{FPdim}(\mathcal{C}^*_{\mathcal{M}}) = \operatorname{FPdim}(\mathcal{C})$, and when $\mathcal{C}$ is pseudo-unitary with its canonical spherical structure, $\mathcal{C}^*_{\mathcal{M}}$ is also pseudo-unitary and satisfies [global dimension](../fusion-and-modular-tensor-categories/quantum-dimension-and-global-dimension.md) equality $\dim(\mathcal{C}^*_{\mathcal{M}}) = \dim(\mathcal{C})$. Furthermore, $\mathcal{M}$ is naturally a $(\mathcal{C}, \mathcal{C}^*_{\mathcal{M}})$-bimodule category, and the canonical action functor induces the biduality equivalence $\mathcal{C} \xrightarrow{\sim} (\mathcal{C}^*_{\mathcal{M}})^*_{\mathcal{M}}$. For $\mathcal{C} = \mathrm{Vec}_G$ and the rank-$1$ module category $\mathcal{M} = \mathrm{Vec}$ corresponding to $(H, \psi) = (G, 1)$, the dual category is $(\mathrm{Vec}_G)^*_{\mathrm{Vec}} \simeq \mathrm{Rep}(G)$.

## Depends on

- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/fusion-category-over-a-field.md)
- [Frobenius–Perron dimension of a fusion category](../fusion-and-modular-tensor-categories/frobenius-perron-dimension.md)
- [Quantum dimensions and global categorical dimension](../fusion-and-modular-tensor-categories/quantum-dimension-and-global-dimension.md)
- [Semisimple module category over a fusion category](module-category-over-a-fusion-category.md)
- [Internal Hom in module categories and Ostrik's algebra reconstruction](module-internal-hom-and-ostrik-reconstruction.md)

## Proof depends on

- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/fusion-category-over-a-field.md)
- [Frobenius–Perron dimension of a fusion category](../fusion-and-modular-tensor-categories/frobenius-perron-dimension.md)
- [Quantum dimensions and global categorical dimension](../fusion-and-modular-tensor-categories/quantum-dimension-and-global-dimension.md)
- [Semisimple module category over a fusion category](module-category-over-a-fusion-category.md)
- [Internal Hom in module categories and Ostrik's algebra reconstruction](module-internal-hom-and-ostrik-reconstruction.md)

## Sources

- [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and Monographs 205, AMS (2015), Sections 7.12 and 7.15](https://doi.org/10.1090/surv/205)
- [V. Ostrik, *Module categories, weak Hopf algebras and modular invariants*, Transform. Groups 8 (2003), 177–206, Section 3.3](https://doi.org/10.1007/s00031-003-0515-6)
