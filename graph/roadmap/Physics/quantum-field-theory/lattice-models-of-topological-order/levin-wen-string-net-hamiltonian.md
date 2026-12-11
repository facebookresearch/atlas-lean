# Levin–Wen string-net Hilbert space and Hamiltonian

For a unitary fusion category $\mathcal{C}$ on a trivalent lattice embedded in a closed oriented surface $\Sigma$, the Levin–Wen string-net Hamiltonian $H_{\mathrm{LW}} = -\sum_v Q_v - \sum_p B_p$ penalizes non-admissible vertex branchings via $Q_v$ and fluctuates plaquette loops via $B_p$ built from skeletal $F$-symbols.

Let $\mathcal{C}$ be a unitary (hence [spherical](../fusion-and-modular-tensor-categories/pivotal-and-spherical-fusion-categories.md) and pseudo-unitary) [fusion category](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/fusion-category-over-a-field.md) over $\mathbb{C}$ with simple objects $\mathrm{Irr}(\mathcal{C})$, [fusion rules](../fusion-and-modular-tensor-categories/fusion-ring-and-fusion-rules.md) $N_{ab}^c$, [quantum dimensions](../fusion-and-modular-tensor-categories/quantum-dimension-and-global-dimension.md) $d_a = \operatorname{FPdim}(X_a) \ge 1$, global dimension $\mathcal{D}^2 = \sum_a d_a^2 \ge 1$, and unitary skeletal [$F$-symbols](../fusion-and-modular-tensor-categories/f-symbols-and-pentagon-equation.md). Let $\Gamma = (V, E, P)$ be a finite directed trivalent graph (for example the honeycomb lattice) cellulating a closed oriented surface $\Sigma$.

Use an **enlarged microscopic Hilbert space** $\mathcal{H}_{\mathrm{LW}}$ with a simple-object label on every edge and a register at each vertex large enough to contain the multiplicity space $V_v(\ell)$ for any incident labelling $\ell$. The admissible states for fixed $\ell$ use only those multiplicity spaces; a forbidden branching has zero such space. In the multiplicity-free case the enlarged space needs only the edge labels: $\mathcal{H}_{\mathrm{LW}}=\bigotimes_{e\in E}\mathbb{C}[\mathrm{Irr}(\mathcal{C})]$.

1. **Vertex branching projector $Q_v$:** At each trivalent vertex $v$ with incident oriented edges carrying labels $(i, j, k)$, $Q_v$ projects orthogonally onto the admissible local multiplicity space for incident labels satisfying the fusion rule ($N_{ij}^k > 0$, accounting for orientation reversal $a \mapsto a^*$). The **string-net subspace** is $\mathcal{H}_{\mathrm{sn}} = \bigcap_{v \in V} \operatorname{im}(Q_v)$.
2. **Plaquette fluctuation operator $B_p$:** For each plaquette $p \in P$ with boundary edges $(e_1, \dots, e_m)$ and external legs $(l_1, \dots, l_m)$, and each $s \in \mathrm{Irr}(\mathcal{C})$, the operator $B_p^s$ acts on locally admissible configurations by fusing a closed loop labeled $s$ into $\partial p$ using $m$ sequential $F$-moves (extend by $0$ only for branching violations on the boundary of $p$; violations away from $p$ do not affect this local action). The **plaquette projector** is

$$
B_p = \frac{1}{\mathcal{D}^2} \sum_{s \in \mathrm{Irr}(\mathcal{C})} d_s \, B_p^s,
$$

where $\mathcal{D}^2 = \dim(\mathcal{C}) \ge 1$ is strictly positive.
3. **Levin–Wen Hamiltonian:**

$$
H_{\mathrm{LW}} = -\sum_{v \in V} Q_v - \sum_{p \in P} B_p.
$$

## Depends on

- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/fusion-category-over-a-field.md)
- [Fusion ring and fusion rules of a fusion category](../fusion-and-modular-tensor-categories/fusion-ring-and-fusion-rules.md)
- [F-symbols and the skeletal pentagon equation](../fusion-and-modular-tensor-categories/f-symbols-and-pentagon-equation.md)
- [Pivotal and spherical fusion categories](../fusion-and-modular-tensor-categories/pivotal-and-spherical-fusion-categories.md)
- [Quantum dimensions and global categorical dimension](../fusion-and-modular-tensor-categories/quantum-dimension-and-global-dimension.md)

## Proof depends on

- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/fusion-category-over-a-field.md)
- [Fusion ring and fusion rules of a fusion category](../fusion-and-modular-tensor-categories/fusion-ring-and-fusion-rules.md)
- [F-symbols and the skeletal pentagon equation](../fusion-and-modular-tensor-categories/f-symbols-and-pentagon-equation.md)
- [Pivotal and spherical fusion categories](../fusion-and-modular-tensor-categories/pivotal-and-spherical-fusion-categories.md)
- [Quantum dimensions and global categorical dimension](../fusion-and-modular-tensor-categories/quantum-dimension-and-global-dimension.md)

## Sources

- [M. A. Levin, X.-G. Wen, *String-net condensation: A physical mechanism for topological phases*, Phys. Rev. B 71 (2005), 045110, Section IV.B](https://doi.org/10.1103/physrevb.71.045110)
- [A. Hahn, R. Wolf, *Generalized string-net model for unitary fusion categories without tetrahedral symmetry*, Phys. Rev. B 102 (2020), 115154, Section II and Appendix C](https://doi.org/10.1103/physrevb.102.115154)
- [C.-H. Lin, M. Levin, F. J. Burnell, *Generalized string-net models: A thorough exposition*, Phys. Rev. B 103 (2021), 195155, Sections II–III and Appendix F](https://doi.org/10.1103/physrevb.103.195155)
