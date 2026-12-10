# Lagrangian algebras in modular tensor categories

A Lagrangian algebra in a modular tensor category $\mathcal{B}$ is a condensable algebra $L \in \mathcal{B}$ with $\operatorname{FPdim}(L)^2 = \operatorname{FPdim}(\mathcal{B})$; such an algebra exists if and only if $\mathcal{B} \simeq \mathcal{Z}(\mathcal{C})$ for a fusion category $\mathcal{C}$, and Lagrangian algebras in $\mathcal{Z}(\mathcal{C})$ classify indecomposable $\mathcal{C}$-module categories.

Let $\mathcal{B}$ be a [modular tensor category](../fusion-and-modular-tensor-categories/modular-tensor-category-and-nondegeneracy.md) over $\mathbb{C}$. A **Lagrangian algebra** in $\mathcal{B}$ is a [condensable (connected étale) algebra](condensable-algebra-in-braided-fusion-category.md) $L \in \mathcal{B}$ satisfying the maximal dimension condition

$$
\operatorname{FPdim}(L)^2 = \operatorname{FPdim}(\mathcal{B}),
$$

equivalently $\mathcal{B}_L^{\mathrm{loc}} \simeq \mathrm{Vec}_{\mathbb{C}}$ (no nontrivial local modules survive condensation of $L$). Writing $L \cong \bigoplus_{a \in \mathrm{Irr}(\mathcal{B})} X_a^{\oplus n_a}$ with $n_a = \dim \operatorname{Hom}_{\mathcal{B}}(X_a, L) \in \mathbb{Z}_{\ge 0}$, in a unitary modular tensor category every constituent $a$ with $n_a > 0$ is bosonic ($\theta_a = 1$), $n_1 = 1$, and the multiplicity vector $n = (n_a)$ is a modular invariant vector satisfying $S n = n$ and $T n = n$.

**Theorem (DMNO characterization of Lagrangian algebras and Drinfeld centers).**

1. A modular tensor category $\mathcal{B}$ over $\mathbb{C}$ admits a Lagrangian algebra $L$ if and only if $\mathcal{B}$ is braided equivalent to the [Drinfeld center](../fusion-and-modular-tensor-categories/drinfeld-center-and-muger-modularity-theorem.md) $\mathcal{Z}(\mathcal{C})$ of a fusion category $\mathcal{C}$; specifically, $\mathcal{B} \simeq \mathcal{Z}(\mathcal{B}_L)$ for the fusion category $\mathcal{B}_L$ of right $L$-modules in $\mathcal{B}$.
2. For any spherical fusion category $\mathcal{C}$ over $\mathbb{C}$, the assignment $\mathcal{M} \mapsto L_{\mathcal{M}} = I_{\mathcal{M}}(\mathbf{1})$ (equivalently the full center $Z(A) \in \mathcal{Z}(\mathcal{C})$ of a separable algebra $A$ with $\mathcal{M} \simeq \mathrm{Mod}_{\mathcal{C}}(A)$ via [Ostrik's algebra reconstruction](module-internal-hom-and-ostrik-reconstruction.md)) establishes a bijection between equivalence classes of indecomposable finite semisimple [$\mathcal{C}$-module categories](module-category-over-a-fusion-category.md) and isomorphism classes of Lagrangian algebras in $\mathcal{Z}(\mathcal{C})$, with $\mathcal{Z}(\mathcal{C})_{L_{\mathcal{M}}} \simeq \mathcal{C}^*_{\mathcal{M}}$.

## Depends on

- [Non-degenerate braiding and modular tensor categories](../fusion-and-modular-tensor-categories/modular-tensor-category-and-nondegeneracy.md)
- [Drinfeld center and Müger's modularity theorem](../fusion-and-modular-tensor-categories/drinfeld-center-and-muger-modularity-theorem.md)
- [Semisimple module category over a fusion category](module-category-over-a-fusion-category.md)
- [Internal Hom in module categories and Ostrik's algebra reconstruction](module-internal-hom-and-ostrik-reconstruction.md)
- [Dual fusion category of a module category](dual-fusion-category.md)
- [Condensable (connected étale) algebra in a braided fusion category](condensable-algebra-in-braided-fusion-category.md)

## Proof depends on

- [Non-degenerate braiding and modular tensor categories](../fusion-and-modular-tensor-categories/modular-tensor-category-and-nondegeneracy.md)
- [Drinfeld center and Müger's modularity theorem](../fusion-and-modular-tensor-categories/drinfeld-center-and-muger-modularity-theorem.md)
- [Semisimple module category over a fusion category](module-category-over-a-fusion-category.md)
- [Internal Hom in module categories and Ostrik's algebra reconstruction](module-internal-hom-and-ostrik-reconstruction.md)
- [Dual fusion category of a module category](dual-fusion-category.md)
- [Categorical Morita equivalence and Drinfeld-center invariance](categorical-morita-equivalence-and-center-invariance.md)
- [Condensable (connected étale) algebra in a braided fusion category](condensable-algebra-in-braided-fusion-category.md)

## Sources

- [A. Davydov, M. Müger, D. Nikshych, V. Ostrik, *The Witt group of non-degenerate braided fusion categories*, J. Reine Angew. Math. 677 (2013), 135–177, Proposition 4.8 and Section 4](https://doi.org/10.1515/crelle.2012.014)
- [L. Kong, *Anyon condensation and tensor categories*, Nucl. Phys. B 886 (2014), 436–482, Section 3 and Theorem 3.18](https://doi.org/10.1016/j.nuclphysb.2014.07.003)
- [J. Fuchs, C. Schweigert, A. Valentino, *Bicategories for boundary conditions and for surface defects in 3-d TFT*, Commun. Math. Phys. 321 (2013), 543–575, Section 3](https://doi.org/10.1007/s00220-013-1723-0)
