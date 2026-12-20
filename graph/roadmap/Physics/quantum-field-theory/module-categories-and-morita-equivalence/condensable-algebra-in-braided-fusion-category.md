# Condensable (connected étale) algebra in a braided fusion category

A condensable (connected étale) algebra in a braided fusion category $\mathcal{B}$ is a commutative separable algebra $A \in \mathcal{B}$ with $\dim \operatorname{Hom}_{\mathcal{B}}(\mathbf{1}, A) = 1$; when $\mathcal{B}$ is modular, its local modules form a modular category of dimension $\operatorname{FPdim}(\mathcal{B}) / \operatorname{FPdim}(A)^2$.

Let $\mathcal{B}$ be a braided [fusion category over $\mathbb{C}$](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/fusion-category-over-a-field.md) with braiding $c_{X,Y}$. An associative unital algebra object $(A, m, u)$ in $\mathcal{B}$ is:

1. **commutative** if $m \circ c_{A,A} = m$;
2. **separable** if $m : A \otimes A \to A$ admits a splitting as an $A$-bimodule morphism (equivalently, the category $\mathcal{B}_A$ of right $A$-modules in $\mathcal{B}$ is semisimple);
3. **connected** (or **haploid**) if $\dim_{\mathbb{C}} \operatorname{Hom}_{\mathcal{B}}(\mathbf{1}, A) = 1$.

A commutative separable algebra is an **étale algebra**, and a connected étale algebra is called a **condensable algebra** (in the theory of anyon condensation; when $\mathcal{B}$ is a [modular tensor category](../fusion-and-modular-tensor-categories/modular-tensor-category-and-nondegeneracy.md), every condensable algebra $A$ with nonzero categorical dimension $\dim A$ satisfies $\theta_A = \mathrm{id}_A$).

For a connected étale algebra $A \in \mathcal{B}$, the category $\mathcal{B}_A$ of right $A$-modules in $\mathcal{B}$ is a fusion category under $\otimes_A$ with $\operatorname{FPdim}(\mathcal{B}_A) = \operatorname{FPdim}(\mathcal{B}) / \operatorname{FPdim}(A)$ (where $\operatorname{FPdim}(A) \ge 1$ is nonzero). A right $A$-module $(M, \rho_M : M \otimes A \to M)$ is **local** (or **dyslectic**) if $\rho_M \circ c_{A,M} \circ c_{M,A} = \rho_M$. The full subcategory $\mathcal{B}_A^{\mathrm{loc}} \subseteq \mathcal{B}_A$ of local modules is a braided fusion category, and when $\mathcal{B}$ is [modular](../fusion-and-modular-tensor-categories/modular-tensor-category-and-nondegeneracy.md), $\mathcal{B}_A^{\mathrm{loc}}$ is again modular with

$$
\operatorname{FPdim}(\mathcal{B}_A^{\mathrm{loc}}) = \frac{\operatorname{FPdim}(\mathcal{B})}{\operatorname{FPdim}(A)^2}.
$$

## Depends on

- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/fusion-category-over-a-field.md)
- [Frobenius–Perron dimension of a fusion category](../fusion-and-modular-tensor-categories/frobenius-perron-dimension.md)
- [Ribbon fusion categories and topological twists](../fusion-and-modular-tensor-categories/ribbon-categories-and-topological-twists.md)
- [Non-degenerate braiding and modular tensor categories](../fusion-and-modular-tensor-categories/modular-tensor-category-and-nondegeneracy.md)

## Proof depends on

- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/fusion-category-over-a-field.md)
- [Frobenius–Perron dimension of a fusion category](../fusion-and-modular-tensor-categories/frobenius-perron-dimension.md)
- [Ribbon fusion categories and topological twists](../fusion-and-modular-tensor-categories/ribbon-categories-and-topological-twists.md)
- [Non-degenerate braiding and modular tensor categories](../fusion-and-modular-tensor-categories/modular-tensor-category-and-nondegeneracy.md)

## Sources

- [A. Davydov, M. Müger, D. Nikshych, V. Ostrik, *The Witt group of non-degenerate braided fusion categories*, J. Reine Angew. Math. 677 (2013), 135–177, Section 3, Proposition 3.30, and Corollary 3.32](https://doi.org/10.1515/crelle.2012.014)
- [L. Kong, *Anyon condensation and tensor categories*, Nucl. Phys. B 886 (2014), 436–482, Section 3](https://doi.org/10.1016/j.nuclphysb.2014.07.003)
- [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and Monographs 205, AMS (2015), Section 8.8](https://doi.org/10.1090/surv/205)
