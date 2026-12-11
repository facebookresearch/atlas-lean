# Equivalence of Turaev–Viro and Reshetikhin–Turaev TQFTs of the Drinfeld center

For any spherical fusion category $\mathcal{C}$ over $\mathbb{C}$ with $\dim(\mathcal{C}) \ne 0$, the 3D Turaev–Viro–Barrett–Westbury state-sum TQFT of $\mathcal{C}$ is naturally isomorphic to the 3D Reshetikhin–Turaev surgery TQFT of its modular Drinfeld center $\mathcal{Z}(\mathcal{C})$.

Let $\mathcal{C}$ be a [spherical fusion category](../fusion-and-modular-tensor-categories/pivotal-and-spherical-fusion-categories.md) over $\mathbb{C}$ with $\dim(\mathcal{C}) \ne 0$, let $Z_{\mathrm{TV}}^{\mathcal{C}} : \mathbf{3Cob} \to \mathbf{Vect}_{\mathbb{C}}$ be the [Turaev–Viro–Barrett–Westbury TQFT](turaev-viro-pachner-invariance.md), and let $\mathcal{Z}(\mathcal{C})$ be its [Drinfeld center](../fusion-and-modular-tensor-categories/drinfeld-center-and-muger-modularity-theorem.md), which is a [modular tensor category](../fusion-and-modular-tensor-categories/modular-tensor-category-and-nondegeneracy.md) with Gauss sum $\tau_+(\mathcal{Z}(\mathcal{C})) = \dim(\mathcal{C}) = \mathcal{D}_{\mathcal{Z}(\mathcal{C})}$ and trivial multiplicative chiral central charge $\tau_+(\mathcal{Z}(\mathcal{C})) / \mathcal{D}_{\mathcal{Z}(\mathcal{C})} = 1$ (hence anomaly-free, requiring no $p_1$-structure framing correction).

**Theorem (Turaev–Virelizier equivalence).** Let $Z_{\mathrm{RT}}^{\mathcal{Z}(\mathcal{C})} : \mathbf{3Cob} \to \mathbf{Vect}_{\mathbb{C}}$ denote the anomaly-free 3D Reshetikhin–Turaev surgery TQFT associated to the modular tensor category $\mathcal{Z}(\mathcal{C})$.

1. There is a monoidal natural isomorphism of $3$-dimensional [Atiyah–Segal TQFTs](atiyah-segal-tqft-axioms.md):

$$
Z_{\mathrm{TV}}^{\mathcal{C}} \cong Z_{\mathrm{RT}}^{\mathcal{Z}(\mathcal{C})}.
$$

2. On every closed oriented $3$-manifold $M$, $Z_{\mathrm{TV}}^{\mathcal{C}}(M) = Z_{\mathrm{RT}}^{\mathcal{Z}(\mathcal{C})}(M)$, and on every closed oriented surface $\Sigma$, $\dim_{\mathbb{C}} Z_{\mathrm{TV}}^{\mathcal{C}}(\Sigma) = \dim_{\mathbb{C}} Z_{\mathrm{RT}}^{\mathcal{Z}(\mathcal{C})}(\Sigma)$; in particular, on the torus $T^2$, $\dim_{\mathbb{C}} Z_{\mathrm{TV}}^{\mathcal{C}}(T^2) = |\mathrm{Irr}(\mathcal{Z}(\mathcal{C}))|$.
3. If $\mathcal{C}$ is itself a unitary modular tensor category, then $\mathcal{Z}(\mathcal{C}) \simeq \mathcal{C} \boxtimes \mathcal{C}^{\mathrm{rev}}$ implies $Z_{\mathrm{TV}}^{\mathcal{C}}(M) = |Z_{\mathrm{RT}}^{\mathcal{C}}(M)|^2$ for every closed oriented $3$-manifold $M$.
4. By [categorical Morita equivalence](../module-categories-and-morita-equivalence/categorical-morita-equivalence-and-center-invariance.md), Morita-equivalent pseudo-unitary (in particular unitary) fusion categories $\mathcal{C}$ and $\mathcal{D}$ equipped with their canonical spherical structures yield isomorphic 3D Turaev–Viro TQFTs ($Z_{\mathrm{TV}}^{\mathcal{C}} \cong Z_{\mathrm{TV}}^{\mathcal{D}}$).

## Expansion

Expanding this high-level comparison theorem requires developing the surgery-TQFT side in finer steps:

- **Framed links, Kirby calculus, and 3-manifold surgery presentations:** Lickorish–Wallace surgery theorem and Kirby I/II moves on framed links in $S^3$.
- **Reshetikhin–Turaev ribbon-graph invariant and 3D surgery TQFT:** construction of $Z_{\mathrm{RT}}^{\mathcal{B}}$ from a modular tensor category $\mathcal{B}$, Kirby color $\Omega = \sum_a d_a X_a$, and anomaly cancellation when $\tau_+(\mathcal{B}) = \mathcal{D}$.
- **Graph TQFT and chain-mail comparison:** Turaev–Virelizier graph-TQFT extension of $Z_{\mathrm{TV}}^{\mathcal{C}}$ to 3-manifolds with $\mathcal{Z}(\mathcal{C})$-colored ribbon graphs and Roberts's chain-mail link equivalence between state sums and surgery invariants.

## Depends on

- [Pivotal and spherical fusion categories](../fusion-and-modular-tensor-categories/pivotal-and-spherical-fusion-categories.md)
- [Atiyah–Segal axioms for topological quantum field theories](atiyah-segal-tqft-axioms.md)
- [Turaev–Viro–Barrett–Westbury state sum](turaev-viro-barrett-westbury-state-sum.md)
- [Pachner-move invariance of the Turaev–Viro–Barrett–Westbury state sum](turaev-viro-pachner-invariance.md)
- [Non-degenerate braiding and modular tensor categories](../fusion-and-modular-tensor-categories/modular-tensor-category-and-nondegeneracy.md)
- [Drinfeld center and Müger's modularity theorem](../fusion-and-modular-tensor-categories/drinfeld-center-and-muger-modularity-theorem.md)
- [Categorical Morita equivalence and Drinfeld-center invariance](../module-categories-and-morita-equivalence/categorical-morita-equivalence-and-center-invariance.md)

## Proof depends on

- [Pivotal and spherical fusion categories](../fusion-and-modular-tensor-categories/pivotal-and-spherical-fusion-categories.md)
- [Atiyah–Segal axioms for topological quantum field theories](atiyah-segal-tqft-axioms.md)
- [Turaev–Viro–Barrett–Westbury state sum](turaev-viro-barrett-westbury-state-sum.md)
- [Pachner-move invariance of the Turaev–Viro–Barrett–Westbury state sum](turaev-viro-pachner-invariance.md)
- [Non-degenerate braiding and modular tensor categories](../fusion-and-modular-tensor-categories/modular-tensor-category-and-nondegeneracy.md)
- [Drinfeld center and Müger's modularity theorem](../fusion-and-modular-tensor-categories/drinfeld-center-and-muger-modularity-theorem.md)
- [Categorical Morita equivalence and Drinfeld-center invariance](../module-categories-and-morita-equivalence/categorical-morita-equivalence-and-center-invariance.md)

## Sources

- [V. Turaev, A. Virelizier, *Monoidal Categories and Topological Field Theory*, Progress in Mathematics 322, Birkhäuser (2017), Theorem 17.1 and Chapter 17](https://doi.org/10.1007/978-3-319-49834-8)
- [J. Roberts, *Skein theory and Turaev–Viro invariants*, Topology 34 (1995), 771–787, Theorem 1](https://doi.org/10.1016/0040-9383(94)00053-0)
- [V. G. Turaev, *Quantum Invariants of Knots and 3-Manifolds*, de Gruyter Studies in Mathematics 18 (2016), Chapters II and VII](https://doi.org/10.1515/9783110435221)
