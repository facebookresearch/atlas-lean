# Categorical Morita equivalence and Drinfeld-center invariance

Two fusion categories $\mathcal{C}$ and $\mathcal{D}$ over $\mathbb{C}$ are categorically Morita equivalent if and only if $\mathcal{D} \simeq \mathcal{C}^*_{\mathcal{M}}$ for some indecomposable $\mathcal{C}$-module category $\mathcal{M}$, which holds if and only if their Drinfeld centers are braided equivalent: $\mathcal{Z}(\mathcal{C}) \simeq \mathcal{Z}(\mathcal{D})$.

Let $\mathcal{C}$ and $\mathcal{D}$ be [fusion categories over $\mathbb{C}$](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/fusion-category-over-a-field.md). A $(\mathcal{C}, \mathcal{D})$-bimodule category $\mathcal{M}$ is **invertible** if the canonical functors $\mathcal{C} \to \mathrm{Fun}_{\mathcal{D}}(\mathcal{M}, \mathcal{M})$ and $\mathcal{D}^{\mathrm{rev}} \to \mathrm{Fun}_{\mathcal{C}}(\mathcal{M}, \mathcal{M})$ are monoidal equivalences. The fusion categories $\mathcal{C}$ and $\mathcal{D}$ are **categorically Morita equivalent** if there exists an invertible $(\mathcal{C}, \mathcal{D})$-bimodule category $\mathcal{M}$.

**Theorem (Schauenburg–Müger–ENO characterization of categorical Morita equivalence).** Let $\mathcal{C}$ and $\mathcal{D}$ be fusion categories over $\mathbb{C}$. The following are equivalent:

1. $\mathcal{C}$ and $\mathcal{D}$ are categorically Morita equivalent.
2. There exists an indecomposable finite semisimple left [$\mathcal{C}$-module category](module-category-over-a-fusion-category.md) $\mathcal{M}$ such that $\mathcal{D}$ is monoidally equivalent to the [dual fusion category](dual-fusion-category.md) $\mathcal{C}^*_{\mathcal{M}}$.
3. There exists a braided monoidal equivalence between their [Drinfeld centers](../fusion-and-modular-tensor-categories/drinfeld-center-and-muger-modularity-theorem.md):

$$
\mathcal{Z}(\mathcal{C}) \simeq \mathcal{Z}(\mathcal{D}).
$$

Moreover, [Frobenius–Perron dimension](../fusion-and-modular-tensor-categories/frobenius-perron-dimension.md) is a Morita invariant ($\operatorname{FPdim}(\mathcal{C}) = \operatorname{FPdim}(\mathcal{D})$), and when $\mathcal{C}$ and $\mathcal{D}$ are pseudo-unitary (in particular unitary) equipped with their canonical spherical structures, the braided equivalence $\mathcal{Z}(\mathcal{C}) \simeq \mathcal{Z}(\mathcal{D})$ is automatically a ribbon (modular) equivalence. In particular, $\mathrm{Vec}_G$ and $\mathrm{Rep}(G)$ are categorically Morita equivalent for every finite group $G$.

## Depends on

- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/fusion-category-over-a-field.md)
- [Frobenius–Perron dimension of a fusion category](../fusion-and-modular-tensor-categories/frobenius-perron-dimension.md)
- [Drinfeld center and Müger's modularity theorem](../fusion-and-modular-tensor-categories/drinfeld-center-and-muger-modularity-theorem.md)
- [Semisimple module category over a fusion category](module-category-over-a-fusion-category.md)
- [Dual fusion category of a module category](dual-fusion-category.md)

## Proof depends on

- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/fusion-category-over-a-field.md)
- [Frobenius–Perron dimension of a fusion category](../fusion-and-modular-tensor-categories/frobenius-perron-dimension.md)
- [Drinfeld center and Müger's modularity theorem](../fusion-and-modular-tensor-categories/drinfeld-center-and-muger-modularity-theorem.md)
- [Semisimple module category over a fusion category](module-category-over-a-fusion-category.md)
- [Dual fusion category of a module category](dual-fusion-category.md)

## Sources

- [P. Schauenburg, *The monoidal center construction and bimodules*, J. Pure Appl. Algebra 158 (2001), 325–346, Theorem 3.3](https://doi.org/10.1016/s0022-4049(00)00040-2)
- [M. Müger, *From subfactors to categories and topology II: The quantum double of tensor categories and subfactors*, J. Pure Appl. Algebra 180 (2003), 159–219, Theorem 7.10](https://doi.org/10.1016/s0022-4049(02)00248-7)
- [P. Etingof, D. Nikshych, V. Ostrik, *Weakly group-theoretical and solvable fusion categories*, Adv. Math. 226 (2011), 176–205, Theorem 3.1](https://doi.org/10.1016/j.aim.2010.06.009)
- [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and Monographs 205, AMS (2015), Theorem 8.12.3](https://doi.org/10.1090/surv/205)
