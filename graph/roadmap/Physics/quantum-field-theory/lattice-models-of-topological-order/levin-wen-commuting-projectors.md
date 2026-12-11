# Commuting-projector property of Levin–Wen string-net Hamiltonians

In the Levin–Wen string-net model of a unitary fusion category $\mathcal{C}$, the vertex operators $Q_v$ and plaquette operators $B_p$ are pairwise commuting Hermitian orthogonal projectors, making $H_{\mathrm{LW}}$ a frustration-free local Hamiltonian with a gap whenever excited states exist.

Let $\mathcal{C}$ be a unitary fusion category over $\mathbb{C}$ with $\mathcal{D}^2 = \dim(\mathcal{C}) \ge 1$, and let $H_{\mathrm{LW}} = -\sum_v Q_v - \sum_p B_p$ be the [Levin–Wen string-net Hamiltonian](levin-wen-string-net-hamiltonian.md) on a finite directed trivalent graph $\Gamma = (V, E, P)$ embedded in a closed oriented surface $\Sigma$.

**Theorem (Commuting projectors of the Levin–Wen model).**

1. **Fusion algebra of plaquette operators:** On the string-net subspace $\mathcal{H}_{\mathrm{sn}} = \bigcap_v \operatorname{im}(Q_v)$, the loop operators $B_p^s$ ($s \in \mathrm{Irr}(\mathcal{C})$) satisfy $(B_p^s)^\dagger = B_p^{s^*}$ and represent the [fusion ring](../fusion-and-modular-tensor-categories/fusion-ring-and-fusion-rules.md) $K_0(\mathcal{C})$:

$$
B_p^r B_p^s = \sum_{t \in \mathrm{Irr}(\mathcal{C})} N_{rs}^t \, B_p^t \qquad (r, s \in \mathrm{Irr}(\mathcal{C})).
$$

2. **Projector and Hermiticity identities:** Using $d_s = d_{s^*} > 0$ and $\sum_r d_r N_{rs}^t = d_s d_t$, every $Q_v$ and $B_p = \mathcal{D}^{-2} \sum_s d_s B_p^s$ is a Hermitian orthogonal projector:

$$
Q_v^\dagger = Q_v = Q_v^2, \qquad B_p^\dagger = B_p = B_p^2.
$$

3. **Pairwise commutativity:** By the [skeletal pentagon equation](../fusion-and-modular-tensor-categories/f-symbols-and-pentagon-equation.md) and unitarity of the $F$-symbols, all local terms pairwise commute on the full Hilbert space $\mathcal{H}_{\mathrm{LW}}$:

$$
[Q_v, Q_{v'}] = 0, \qquad [Q_v, B_p] = 0, \qquad [B_p, B_{p'}] = 0 \qquad (v, v' \in V,\; p, p' \in P).
$$

Consequently, $H_{\mathrm{LW}}$ is frustration-free with exact ground-state energy $E_0 = -|V| - |P|$ and, if excited states exist, a uniform spectral gap $\Delta E \ge 1$ independent of system size.

## Depends on

- [Levin–Wen string-net Hilbert space and Hamiltonian](levin-wen-string-net-hamiltonian.md)
- [Fusion ring and fusion rules of a fusion category](../fusion-and-modular-tensor-categories/fusion-ring-and-fusion-rules.md)
- [F-symbols and the skeletal pentagon equation](../fusion-and-modular-tensor-categories/f-symbols-and-pentagon-equation.md)
- [Quantum dimensions and global categorical dimension](../fusion-and-modular-tensor-categories/quantum-dimension-and-global-dimension.md)

## Proof depends on

- [Levin–Wen string-net Hilbert space and Hamiltonian](levin-wen-string-net-hamiltonian.md)
- [Fusion ring and fusion rules of a fusion category](../fusion-and-modular-tensor-categories/fusion-ring-and-fusion-rules.md)
- [F-symbols and the skeletal pentagon equation](../fusion-and-modular-tensor-categories/f-symbols-and-pentagon-equation.md)
- [Quantum dimensions and global categorical dimension](../fusion-and-modular-tensor-categories/quantum-dimension-and-global-dimension.md)

## Sources

- [M. A. Levin, X.-G. Wen, *String-net condensation: A physical mechanism for topological phases*, Phys. Rev. B 71 (2005), 045110, Section IV.B and Appendix C](https://doi.org/10.1103/physrevb.71.045110)
- [A. Hahn, R. Wolf, *Generalized string-net model for unitary fusion categories without tetrahedral symmetry*, Phys. Rev. B 102 (2020), 115154, Section II and Appendix C](https://doi.org/10.1103/physrevb.102.115154)
- [C.-H. Lin, M. Levin, F. J. Burnell, *Generalized string-net models: A thorough exposition*, Phys. Rev. B 103 (2021), 195155, Section III and Appendix F](https://doi.org/10.1103/physrevb.103.195155)
