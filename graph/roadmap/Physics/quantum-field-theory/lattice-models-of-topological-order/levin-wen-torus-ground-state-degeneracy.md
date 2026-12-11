# Ground-state degeneracy of the Levin–Wen model on the torus

For a multiplicity-free unitary fusion category $\mathcal{C}$ with tetrahedrally symmetric $6j$-symbols, the Levin–Wen ground-state degeneracy on a closed oriented surface $\Sigma$ equals $Z_{\mathrm{TV}}^{\mathcal{C}}(\Sigma \times S^1)$, which on the torus equals $|\mathrm{Irr}(\mathcal{Z}(\mathcal{C}))|$.

Let $\mathcal{C}$ be a multiplicity-free unitary fusion category over $\mathbb{C}$ ($N_{ab}^c \in \{0, 1\}$) with tetrahedrally symmetric unitary $6j$-symbols and [Drinfeld center](../fusion-and-modular-tensor-categories/drinfeld-center-and-muger-modularity-theorem.md) $\mathcal{Z}(\mathcal{C})$, and let $H_{\mathrm{LW}} = -\sum_v Q_v - \sum_p B_p$ be the [Levin–Wen string-net Hamiltonian](levin-wen-string-net-hamiltonian.md) on a finite directed trivalent cellulation $\Gamma$ of a closed oriented surface $\Sigma$, with frustration-free [ground-state subspace](levin-wen-commuting-projectors.md) $\mathcal{H}_{\mathrm{gs}}(\Sigma) = \operatorname{im}\bigl(\prod_v Q_v \prod_p B_p\bigr)$.

**Theorem (Turaev–Viro state-space equivalence and torus degeneracy).**

1. **Turaev–Viro state space for modular multiplicity-free input (König–Kuperberg–Reichardt):** When $\mathcal{C}$ is a unitary [modular tensor category](../fusion-and-modular-tensor-categories/modular-tensor-category-and-nondegeneracy.md) with fusion multiplicities $N_{ab}^c \in \{0, 1\}$, there is an isomorphism of finite-dimensional complex vector spaces

$$
\mathcal{H}_{\mathrm{gs}}(\Sigma) \cong Z_{\mathrm{TV}}^{\mathcal{C}}(\Sigma),
$$

identifying $\mathcal{H}_{\mathrm{gs}}(\Sigma)$ with the [Turaev–Viro–Barrett–Westbury](../state-sum-tqfts-and-higher-gauge-theory/turaev-viro-pachner-invariance.md) TQFT state space of $\Sigma$ (independent of the trivalent cellulation $\Gamma$).
2. **Surface and torus ground-state degeneracy (Hu–Geer–Wu):** For any multiplicity-free unitary fusion category $\mathcal{C}$ with tetrahedrally symmetric $6j$-symbols on a closed oriented surface $\Sigma$, the ground-state degeneracy equals the [Turaev–Viro–Barrett–Westbury state sum](../state-sum-tqfts-and-higher-gauge-theory/turaev-viro-barrett-westbury-state-sum.md) on $\Sigma \times S^1$:

$$
\dim_{\mathbb{C}} \mathcal{H}_{\mathrm{gs}}(\Sigma) = Z_{\mathrm{TV}}^{\mathcal{C}}(\Sigma \times S^1).
$$

In particular, on the $2$-torus $\Sigma = T^2$, by the [Turaev–Virelizier equivalence](../state-sum-tqfts-and-higher-gauge-theory/turaev-viro-equals-reshetikhin-turaev-of-center.md),

$$
\dim_{\mathbb{C}} \mathcal{H}_{\mathrm{gs}}(T^2) = Z_{\mathrm{TV}}^{\mathcal{C}}(T^2 \times S^1) = \bigl|\mathrm{Irr}(\mathcal{Z}(\mathcal{C}))\bigr|.
$$

## Depends on

- [Levin–Wen string-net Hilbert space and Hamiltonian](levin-wen-string-net-hamiltonian.md)
- [Commuting-projector property of Levin–Wen string-net Hamiltonians](levin-wen-commuting-projectors.md)
- [Non-degenerate braiding and modular tensor categories](../fusion-and-modular-tensor-categories/modular-tensor-category-and-nondegeneracy.md)
- [Drinfeld center and Müger's modularity theorem](../fusion-and-modular-tensor-categories/drinfeld-center-and-muger-modularity-theorem.md)
- [Turaev–Viro–Barrett–Westbury state sum](../state-sum-tqfts-and-higher-gauge-theory/turaev-viro-barrett-westbury-state-sum.md)
- [Pachner-move invariance of the Turaev–Viro–Barrett–Westbury state sum](../state-sum-tqfts-and-higher-gauge-theory/turaev-viro-pachner-invariance.md)
- [Equivalence of Turaev–Viro and Reshetikhin–Turaev TQFTs of the Drinfeld center](../state-sum-tqfts-and-higher-gauge-theory/turaev-viro-equals-reshetikhin-turaev-of-center.md)

## Proof depends on

- [Levin–Wen string-net Hilbert space and Hamiltonian](levin-wen-string-net-hamiltonian.md)
- [Commuting-projector property of Levin–Wen string-net Hamiltonians](levin-wen-commuting-projectors.md)
- [Non-degenerate braiding and modular tensor categories](../fusion-and-modular-tensor-categories/modular-tensor-category-and-nondegeneracy.md)
- [Drinfeld center and Müger's modularity theorem](../fusion-and-modular-tensor-categories/drinfeld-center-and-muger-modularity-theorem.md)
- [Turaev–Viro–Barrett–Westbury state sum](../state-sum-tqfts-and-higher-gauge-theory/turaev-viro-barrett-westbury-state-sum.md)
- [Pachner-move invariance of the Turaev–Viro–Barrett–Westbury state sum](../state-sum-tqfts-and-higher-gauge-theory/turaev-viro-pachner-invariance.md)
- [Equivalence of Turaev–Viro and Reshetikhin–Turaev TQFTs of the Drinfeld center](../state-sum-tqfts-and-higher-gauge-theory/turaev-viro-equals-reshetikhin-turaev-of-center.md)

## Sources

- [R. König, G. Kuperberg, B. W. Reichardt, *Quantum computation with Turaev–Viro codes*, Ann. Physics 325 (2010), 2707–2749, Sections 6.6 and 7.2–7.3](https://doi.org/10.1016/j.aop.2010.08.001)
- [Y. Hu, N. Geer, Y.-S. Wu, *Full dyon excitation spectrum in extended Levin–Wen models*, Phys. Rev. B 97 (2018), 195154, Section XI.A, eq. (127)](https://doi.org/10.1103/physrevb.97.195154)
- [V. Turaev, A. Virelizier, *Monoidal Categories and Topological Field Theory*, Progress in Mathematics 322, Birkhäuser (2017), Chapters 13 and 17](https://doi.org/10.1007/978-3-319-49834-8)
