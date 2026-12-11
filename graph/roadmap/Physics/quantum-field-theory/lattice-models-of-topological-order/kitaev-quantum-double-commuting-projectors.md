# Commuting projectors and torus ground-state degeneracy of Kitaev D(G)

In Kitaev's quantum double model $H_{D(G)}$, all vertex and plaquette operators are pairwise commuting orthogonal projectors, the frustration-free ground subspace is isomorphic to $G$-invariant functions on $\operatorname{Hom}(\pi_1(\Sigma), G)$, and the torus ground-state degeneracy equals $|\mathrm{Irr}(\mathcal{Z}(\mathrm{Vec}_G))|$.

Let $G$ be a finite group ($|G| \ge 1$) and let $H_{D(G)} = -\sum_v A_v - \sum_p B_p$ be the [Kitaev quantum double lattice Hamiltonian](kitaev-quantum-double-lattice-hamiltonian.md) on a finite oriented cellulation $\Gamma = (V, E, P)$ of a closed connected oriented surface $\Sigma$.

**Theorem (Commuting projectors and topological ground-state degeneracy).**

1. **Orthogonal commuting projectors:** For all $v, v' \in V$ and $p, p' \in P$,

$$
A_v^\dagger = A_v = A_v^2, \qquad B_p^\dagger = B_p = B_p^2, \qquad [A_v, A_{v'}] = [B_p, B_{p'}] = [A_v, B_p] = 0.
$$

2. **Frustration-free ground-state subspace:** The ground-state energy is $E_0 = -|V| - |P|$, and the ground-state subspace $\mathcal{H}_{\mathrm{gs}}(\Sigma) = \{|\psi\rangle \in \mathcal{H} : A_v |\psi\rangle = B_p |\psi\rangle = |\psi\rangle \text{ for all } v, p\}$ is canonically isomorphic to the space of $G$-conjugation-invariant complex functions on flat $G$-bundles over $\Sigma$:

$$
\mathcal{H}_{\mathrm{gs}}(\Sigma) \cong \mathbb{C}\bigl[\operatorname{Hom}(\pi_1(\Sigma), G) / G\bigr],
$$

which coincides with the untwisted 3D [Dijkgraaf–Witten](../state-sum-tqfts-and-higher-gauge-theory/dijkgraaf-witten-triangulation-invariance.md) state space $Z_{\mathrm{DW}}^{G,1}(\Sigma)$ and is independent of the cellulation $\Gamma$.
3. **Torus degeneracy:** For the $2$-torus $\Sigma = T^2$ ($\pi_1(T^2) \cong \mathbb{Z}^2$), the ground-state degeneracy equals the number of conjugacy classes of commuting pairs in $G$, hence the rank of the [quantum double representation category](kitaev-quantum-double-hopf-algebra.md) $\mathrm{Rep}(D(G)) \simeq \mathcal{Z}(\mathrm{Vec}_G)$:

$$
\dim_{\mathbb{C}} \mathcal{H}_{\mathrm{gs}}(T^2) = \bigl|\operatorname{Hom}(\mathbb{Z}^2, G) / G\bigr| = \frac{|\{(g, h, k) \in G^3 : gh = hg,\; gk = kg,\; hk = kh\}|}{|G|} = |\mathrm{Irr}(D(G))| = |\mathrm{Irr}(\mathcal{Z}(\mathrm{Vec}_G))|.
$$

For $G = \mathbb{Z}/2$, this gives $8/2 = 4$, recovering the $4$-fold degeneracy of the [toric code](../../../QuantumInformation/quantum-error-correction/topological-codes/toric-code-encodes-two-qubits.md).

## Depends on

- [Kitaev quantum double algebra D(G) and equivalence with Z(Vec_G)](kitaev-quantum-double-hopf-algebra.md)
- [Kitaev quantum double lattice Hamiltonian on triangulations](kitaev-quantum-double-lattice-hamiltonian.md)
- [Triangulation and cohomology-class invariance of Dijkgraaf–Witten theory](../state-sum-tqfts-and-higher-gauge-theory/dijkgraaf-witten-triangulation-invariance.md)
- [The toric code encodes two qubits](../../../QuantumInformation/quantum-error-correction/topological-codes/toric-code-encodes-two-qubits.md)

## Proof depends on

- [Kitaev quantum double algebra D(G) and equivalence with Z(Vec_G)](kitaev-quantum-double-hopf-algebra.md)
- [Kitaev quantum double lattice Hamiltonian on triangulations](kitaev-quantum-double-lattice-hamiltonian.md)
- [Triangulation and cohomology-class invariance of Dijkgraaf–Witten theory](../state-sum-tqfts-and-higher-gauge-theory/dijkgraaf-witten-triangulation-invariance.md)
- [The toric code check operators commute](../../../QuantumInformation/quantum-error-correction/topological-codes/toric-code-check-operators-commute.md)
- [The toric code encodes two qubits](../../../QuantumInformation/quantum-error-correction/topological-codes/toric-code-encodes-two-qubits.md)

## Sources

- [A. Yu. Kitaev, *Fault-tolerant quantum computation by anyons*, Ann. Physics 303 (2003), 2–30, Section 5 (arXiv:quant-ph/9707021v1, Section 4)](https://doi.org/10.1016/s0003-4916(02)00018-0)
- [H. Bombin, M. A. Martin-Delgado, *Family of non-Abelian Kitaev models on a lattice: Topological condensation and confinement*, Phys. Rev. B 78 (2008), 115421, Section II](https://doi.org/10.1103/physrevb.78.115421)
