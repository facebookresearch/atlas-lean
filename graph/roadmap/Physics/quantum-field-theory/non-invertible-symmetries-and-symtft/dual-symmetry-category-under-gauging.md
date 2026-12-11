# Dual symmetry category under generalized gauging

Gauging a 1+1D theory with fusion-category symmetry $\mathcal{C}$ by a symmetric separable Frobenius algebra $A \in \mathcal{C}$ produces a gauged theory whose topological defect lines form the dual fusion category $\mathcal{C}^*_{\mathcal{M}} \simeq {}_A \mathcal{C}_A$, which is categorically Morita equivalent to $\mathcal{C}$.

Let $\mathcal{T}$ be a 1+1D quantum field theory with [fusion-category symmetry](fusion-category-symmetries-in-two-dimensions.md) $\mathcal{C}$, and let $A \in \mathcal{C}$ be an indecomposable symmetric separable [Frobenius algebra](gauging-categorical-symmetries-frobenius-algebras.md), corresponding under [Ostrik's reconstruction theorem](../module-categories-and-morita-equivalence/module-internal-hom-and-ostrik-reconstruction.md) to the indecomposable finite semisimple left $\mathcal{C}$-module category $\mathcal{M} = \mathrm{Mod}_{\mathcal{C}}(A)$.

**Theorem (Dual categorical symmetry and invertibility of gauging).**

1. **Dual symmetry category:** Topological defect lines of the gauged theory $\mathcal{T}/A$ correspond to $A$-bimodules in $\mathcal{C}$ equipped with the relative tensor product $\otimes_A$, forming a unitary fusion category monoidally equivalent to the [dual fusion category](../module-categories-and-morita-equivalence/dual-fusion-category.md):

$$
\mathcal{C}_{\mathrm{dual}} \simeq ({}_A \mathcal{C}_A, \otimes_A, A) \simeq \mathcal{C}^*_{\mathcal{M}} = \mathrm{Fun}_{\mathcal{C}}(\mathcal{M}, \mathcal{M})^{\mathrm{rev}}.
$$

2. **Morita invariance and regauging:** The original and dual symmetry categories $\mathcal{C}$ and $\mathcal{C}^*_{\mathcal{M}}$ are [categorically Morita equivalent](../module-categories-and-morita-equivalence/categorical-morita-equivalence-and-center-invariance.md) (sharing the same Drinfeld center $\mathcal{Z}(\mathcal{C}) \simeq \mathcal{Z}(\mathcal{C}^*_{\mathcal{M}})$), and there exists a dual Frobenius algebra $A^\vee \in \mathcal{C}^*_{\mathcal{M}}$ such that $(\mathcal{T}/A)/A^\vee \cong \mathcal{T}$.
3. **Finite-group gauging:** For $\mathcal{C} = \mathrm{Vec}_G$ (non-anomalous finite group $G$) and the group algebra $A = \mathbb{C}[G]$ ($\mathcal{M} = \mathrm{Vec}$), the dual symmetry category of $\mathcal{T}/G$ is $\mathrm{Rep}(G)$, whose simple lines are irreducible representations of $G$ with quantum dimensions $d_\rho = \dim \rho$; whenever $G$ is non-abelian, $\mathrm{Rep}(G)$ contains non-invertible symmetries ($d_\rho > 1$).

## Depends on

- [Topological defect lines and fusion-category symmetries in 1+1D](fusion-category-symmetries-in-two-dimensions.md)
- [Generalized gauging of categorical symmetries via Frobenius algebras](gauging-categorical-symmetries-frobenius-algebras.md)
- [Internal Hom in module categories and Ostrik's algebra reconstruction](../module-categories-and-morita-equivalence/module-internal-hom-and-ostrik-reconstruction.md)
- [Dual fusion category of a module category](../module-categories-and-morita-equivalence/dual-fusion-category.md)
- [Categorical Morita equivalence and Drinfeld-center invariance](../module-categories-and-morita-equivalence/categorical-morita-equivalence-and-center-invariance.md)

## Proof depends on

- [Topological defect lines and fusion-category symmetries in 1+1D](fusion-category-symmetries-in-two-dimensions.md)
- [Generalized gauging of categorical symmetries via Frobenius algebras](gauging-categorical-symmetries-frobenius-algebras.md)
- [Internal Hom in module categories and Ostrik's algebra reconstruction](../module-categories-and-morita-equivalence/module-internal-hom-and-ostrik-reconstruction.md)
- [Dual fusion category of a module category](../module-categories-and-morita-equivalence/dual-fusion-category.md)
- [Categorical Morita equivalence and Drinfeld-center invariance](../module-categories-and-morita-equivalence/categorical-morita-equivalence-and-center-invariance.md)

## Sources

- [L. Bhardwaj, Y. Tachikawa, *On finite symmetries and their gauging in two dimensions*, JHEP 03 (2018), 189, Section 3](https://doi.org/10.1007/jhep03(2018)189)
- [D. Gaiotto, J. Kulp, *Orbifold groupoids*, JHEP 02 (2021), 132, Section 2](https://doi.org/10.1007/jhep02(2021)132)
- [R. Thorngren, Y. Wang, *Fusion category symmetry. Part I. Anomaly in-flow and gapped phases*, JHEP 04 (2024), 132, Section 3](https://doi.org/10.1007/jhep04(2024)132)
