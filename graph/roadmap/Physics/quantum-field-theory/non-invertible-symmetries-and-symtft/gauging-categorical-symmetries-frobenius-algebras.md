# Generalized gauging of categorical symmetries via Frobenius algebras

Gauging a finite fusion-category symmetry $\mathcal{C}$ in a 1+1D quantum field theory consists of inserting a fine trivalent network of a symmetric separable Frobenius algebra object $A \in \mathcal{C}$ dual to a triangulation of spacetime, yielding a triangulation-independent gauged theory $\mathcal{T}/A$.

Let $\mathcal{C}$ be a unitary (spherical) [fusion category](../../../CategoryTheory/monoidal-categories/fusion-categories/fusion-category-over-a-field.md) over $\mathbb{C}$ realized as [topological defect lines](fusion-category-symmetries-in-two-dimensions.md) of a 1+1D quantum field theory $\mathcal{T}$. An associative unital algebra and coassociative counital coalgebra $(A, \mu, \eta, \Delta, \varepsilon)$ inside $\mathcal{C}$ is a **symmetric separable Frobenius algebra** (also called a **special symmetric Frobenius algebra** when $\varepsilon \circ \eta = d_A$) if it satisfies:

1. **Frobenius relation:** $(\mu \otimes \mathrm{id}_A) \circ \alpha_{A,A,A}^{-1} \circ (\mathrm{id}_A \otimes \Delta) = \Delta \circ \mu = (\mathrm{id}_A \otimes \mu) \circ \alpha_{A,A,A} \circ (\Delta \otimes \mathrm{id}_A)$;
2. **Separability (bubble-removal):** $\mu \circ \Delta = \mathrm{id}_A$;
3. **Symmetry:** the left and right dual morphisms $A \xrightarrow{\sim} A^*$ induced by the pairing $\varepsilon \circ \mu$ coincide via the [pivotal structure](../fusion-and-modular-tensor-categories/pivotal-and-spherical-fusion-categories.md) of $\mathcal{C}$.

Given a closed oriented surface $\Sigma$ with a finite triangulation $\mathcal{T}_{\Sigma}$ (and dual trivalent graph $\Gamma^*$), the **gauged (orbifold) partition function** $Z_{\mathcal{T}/A}(\Sigma)$ is defined by decorating every edge of $\Gamma^*$ with the defect line $A$ and every trivalent vertex of $\Gamma^*$ with $\mu$ or $\Delta$:

$$
Z_{\mathcal{T}/A}(\Sigma) = Z_{\mathcal{T}}\bigl(\Sigma;\, \text{mesh of } (A, \mu, \Delta) \text{ on } \Gamma^*\bigr).
$$

Associativity and the Frobenius relation guarantee invariance under 2D [Pachner](../state-sum-tqfts-and-higher-gauge-theory/pachner-moves-and-pl-triangulation-equivalence.md) $2\text{--}2$ moves, separability guarantees invariance under 2D Pachner $1\text{--}3$ moves (removing $A$-bubbles), and symmetry ensures independence from the dual edge orientations. When $\mathcal{C} = \mathrm{Vec}_G^\omega$, connected (haploid) symmetric separable Frobenius algebras correspond to pairs $(H, \psi)$ satisfying $d(\psi^{-1}) = \omega|_H$, whose Morita classes classify indecomposable module categories under [Ostrik's classification](../module-categories-and-morita-equivalence/ostrik-classification-of-vec-g-omega-modules.md), recovering ordinary finite-group orbifolding by an anomaly-free subgroup $H \le G$ with discrete torsion $\psi$.

## Depends on

- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/fusion-categories/fusion-category-over-a-field.md)
- [Pivotal and spherical fusion categories](../fusion-and-modular-tensor-categories/pivotal-and-spherical-fusion-categories.md)
- [Ostrik's classification of module categories over Vec_G^omega](../module-categories-and-morita-equivalence/ostrik-classification-of-vec-g-omega-modules.md)
- [Pachner's theorem on bistellar moves and PL manifold equivalence](../state-sum-tqfts-and-higher-gauge-theory/pachner-moves-and-pl-triangulation-equivalence.md)
- [Topological defect lines and fusion-category symmetries in 1+1D](fusion-category-symmetries-in-two-dimensions.md)

## Proof depends on

- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/fusion-categories/fusion-category-over-a-field.md)
- [Pivotal and spherical fusion categories](../fusion-and-modular-tensor-categories/pivotal-and-spherical-fusion-categories.md)
- [Ostrik's classification of module categories over Vec_G^omega](../module-categories-and-morita-equivalence/ostrik-classification-of-vec-g-omega-modules.md)
- [Pachner's theorem on bistellar moves and PL manifold equivalence](../state-sum-tqfts-and-higher-gauge-theory/pachner-moves-and-pl-triangulation-equivalence.md)
- [Topological defect lines and fusion-category symmetries in 1+1D](fusion-category-symmetries-in-two-dimensions.md)

## Sources

- [J. Fuchs, I. Runkel, C. Schweigert, *TFT construction of RCFT correlators I: Partition functions*, Nucl. Phys. B 646 (2002), 353–497, Section 5, eq. (5.10)](https://doi.org/10.1016/s0550-3213(02)00744-7)
- [N. Carqueville, I. Runkel, *Orbifold completion of defect bicategories*, Quantum Topol. 7 (2016), 203–279, Section 3](https://doi.org/10.4171/qt/76)
- [L. Bhardwaj, Y. Tachikawa, *On finite symmetries and their gauging in two dimensions*, JHEP 03 (2018), 189, Section 4.3](https://doi.org/10.1007/jhep03(2018)189)
- [D. Gaiotto, J. Kulp, *Orbifold groupoids*, JHEP 02 (2021), 132, Section 2](https://doi.org/10.1007/jhep02(2021)132)
