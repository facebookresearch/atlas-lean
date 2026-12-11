# Ground-state degeneracy of the Levin–Wen model on the torus

The ground-state subspace of the Levin–Wen string-net Hamiltonian for a unitary fusion category $\mathcal{C}$ on a closed oriented surface $\Sigma$ is isomorphic to the Turaev–Viro state space $Z_{\mathrm{TV}}^{\mathcal{C}}(\Sigma)$, and on the torus its degeneracy equals $|\mathrm{Irr}(\mathcal{Z}(\mathcal{C}))|$.

Let $\mathcal{C}$ be a unitary fusion category over $\mathbb{C}$ with [Drinfeld center](../fusion-and-modular-tensor-categories/drinfeld-center-and-muger-modularity-theorem.md) $\mathcal{Z}(\mathcal{C})$, and let $H_{\mathrm{LW}} = -\sum_v Q_v - \sum_p B_p$ be the [Levin–Wen string-net Hamiltonian](levin-wen-string-net-hamiltonian.md) on a finite directed trivalent cellulation $\Gamma$ of a closed oriented surface $\Sigma$.

**Theorem (Topological ground-state subspace and torus degeneracy).**

1. **Equivalence with the Turaev–Viro state space:** Let $\mathcal{H}_{\mathrm{gs}}(\Sigma) = \operatorname{im}\bigl(\prod_v Q_v \prod_p B_p\bigr)$ be the frustration-free [ground-state subspace](levin-wen-commuting-projectors.md). There is a canonical isomorphism of finite-dimensional complex vector spaces

$$
\mathcal{H}_{\mathrm{gs}}(\Sigma) \cong Z_{\mathrm{TV}}^{\mathcal{C}}(\Sigma),
$$

identifying $\mathcal{H}_{\mathrm{gs}}(\Sigma)$ with the [Turaev–Viro–Barrett–Westbury](../state-sum-tqfts-and-higher-gauge-theory/turaev-viro-pachner-invariance.md) TQFT state space of $\Sigma$, invariant under 2D Pachner moves (hence independent of the choice of trivalent cellulation $\Gamma$).
2. **Torus ground-state degeneracy:** When $\Sigma = T^2$ is the $2$-torus, evaluating the trace of the ground-state projector $\operatorname{tr}_{\mathcal{H}_{\mathrm{sn}}}\!\bigl(\prod_p B_p\bigr)$ equals the $3$-torus partition function $Z_{\mathrm{TV}}^{\mathcal{C}}(T^2 \times S^1)$, yielding

$$
\dim_{\mathbb{C}} \mathcal{H}_{\mathrm{gs}}(T^2) = \bigl|\mathrm{Irr}(\mathcal{Z}(\mathcal{C}))\bigr|.
$$

In particular, when $\mathcal{C}$ is itself a unitary [modular tensor category](../fusion-and-modular-tensor-categories/modular-tensor-category-and-nondegeneracy.md), $\mathcal{Z}(\mathcal{C}) \simeq \mathcal{C} \boxtimes \mathcal{C}^{\mathrm{rev}}$ gives $\dim_{\mathbb{C}} \mathcal{H}_{\mathrm{gs}}(T^2) = |\mathrm{Irr}(\mathcal{C})|^2$; for $\mathcal{C} = \mathrm{Ising}$ (rank $3$, [Ising fusion category](../fusion-and-modular-tensor-categories/ising-fusion-category-and-quantum-dimensions.md)), $\dim_{\mathbb{C}} \mathcal{H}_{\mathrm{gs}}(T^2) = 9$, whereas for $\mathcal{C} = \mathrm{Vec}_G$, $\dim_{\mathbb{C}} \mathcal{H}_{\mathrm{gs}}(T^2) = |\mathrm{Irr}(D(G))|$ ([Kitaev quantum double](kitaev-quantum-double-hopf-algebra.md)).

## Depends on

- [Levin–Wen string-net Hilbert space and Hamiltonian](levin-wen-string-net-hamiltonian.md)
- [Commuting-projector property of Levin–Wen string-net Hamiltonians](levin-wen-commuting-projectors.md)
- [Non-degenerate braiding and modular tensor categories](../fusion-and-modular-tensor-categories/modular-tensor-category-and-nondegeneracy.md)
- [Drinfeld center and Müger's modularity theorem](../fusion-and-modular-tensor-categories/drinfeld-center-and-muger-modularity-theorem.md)
- [Ising fusion ring, quantum dimensions, and non-invertibility](../fusion-and-modular-tensor-categories/ising-fusion-category-and-quantum-dimensions.md)
- [Kitaev quantum double algebra D(G) and equivalence with Z(Vec_G)](kitaev-quantum-double-hopf-algebra.md)
- [Pachner-move invariance of the Turaev–Viro–Barrett–Westbury state sum](../state-sum-tqfts-and-higher-gauge-theory/turaev-viro-pachner-invariance.md)

## Proof depends on

- [Levin–Wen string-net Hilbert space and Hamiltonian](levin-wen-string-net-hamiltonian.md)
- [Commuting-projector property of Levin–Wen string-net Hamiltonians](levin-wen-commuting-projectors.md)
- [Non-degenerate braiding and modular tensor categories](../fusion-and-modular-tensor-categories/modular-tensor-category-and-nondegeneracy.md)
- [Drinfeld center and Müger's modularity theorem](../fusion-and-modular-tensor-categories/drinfeld-center-and-muger-modularity-theorem.md)
- [Ising fusion ring, quantum dimensions, and non-invertibility](../fusion-and-modular-tensor-categories/ising-fusion-category-and-quantum-dimensions.md)
- [Kitaev quantum double algebra D(G) and equivalence with Z(Vec_G)](kitaev-quantum-double-hopf-algebra.md)
- [Pachner-move invariance of the Turaev–Viro–Barrett–Westbury state sum](../state-sum-tqfts-and-higher-gauge-theory/turaev-viro-pachner-invariance.md)
- [Equivalence of Turaev–Viro and Reshetikhin–Turaev TQFTs of the Drinfeld center](../state-sum-tqfts-and-higher-gauge-theory/turaev-viro-equals-reshetikhin-turaev-of-center.md)

## Sources

- [R. König, G. Kuperberg, B. W. Reichardt, *Quantum computation with Turaev–Viro codes*, Ann. Physics 325 (2010), 2707–2749, Sections 4 and 5](https://doi.org/10.1016/j.aop.2010.08.001)
- [Y. Hu, N. Geer, Y.-S. Wu, *Full dyon excitation spectrum in extended Levin–Wen models*, Phys. Rev. B 97 (2018), 195154, Section IV](https://doi.org/10.1103/physrevb.97.195154)
- [V. Turaev, A. Virelizier, *Monoidal Categories and Topological Field Theory*, Progress in Mathematics 322, Birkhäuser (2017), Chapters 13 and 17](https://doi.org/10.1007/978-3-319-49834-8)
