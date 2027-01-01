# Kitaev quantum double lattice Hamiltonian on triangulations

Given a finite group $G$ and an oriented cellulation or triangulation $\Gamma$ of a closed oriented surface $\Sigma$, Kitaev's quantum double Hamiltonian acts on $\mathcal{H} = \bigotimes_{e \in E} \mathbb{C}[G]$ as a sum of local vertex gauge projectors $A_v$ and plaquette flatness projectors $B_p$, generalizing the $\mathbb{Z}/2$ toric code.

Let $G$ be a finite group ($|G| \ge 1$) and let $\Gamma = (V, E, P)$ be a finite oriented cellulation (in particular a triangulation or ribbon graph) of a closed oriented surface $\Sigma$. Equip each edge $e \in E$ with a chosen orientation and local Hilbert space $\mathcal{H}_e = \mathbb{C}[G]$ with orthonormal basis $\{|z\rangle : z \in G\}$, forming the total Hilbert space $\mathcal{H} = \bigotimes_{e \in E} \mathbb{C}[G]$ of dimension $|G|^{|E|}$.

A **site** $s = (v, p)$ is an incident vertex-plaquette pair with a marked corner, which says which occurrence of $v$ on $\partial p$ to use when the boundary visits $v$ more than once. For each $g \in G$, the **vertex gauge operator** $A_v^g$ acts on every edge $e$ incident to $v$ by left multiplication $|z_e\rangle \mapsto |g z_e\rangle$ if $e$ points away from $v$ and right multiplication $|z_e\rangle \mapsto |z_e g^{-1}\rangle$ if $e$ points toward $v$ (with conjugation if $e$ is a loop at $v$). For each $h \in G$, the **plaquette holonomy projector** $B_s^h$ at $s = (v, p)$ projects onto edge configurations whose counterclockwise boundary holonomy around $\partial p$ starting at that marked corner equals $h$:

$$
B_s^h |z_{e_1}, \dots, z_{e_k}\rangle = \delta_{h, \, z_{e_1}^{\sigma_1} \cdots z_{e_k}^{\sigma_k}} |z_{e_1}, \dots, z_{e_k}\rangle,
$$

where $\sigma_j = +1$ if $e_j$ agrees with the counterclockwise boundary orientation of $p$ and $\sigma_j = -1$ otherwise. At every site $s = (v, p)$, the operators $P_h g \mapsto B_s^h A_v^g$ define a unitary representation of the [quantum double algebra $D(G)$](kitaev-quantum-double-hopf-algebra.md).

Defining the **vertex projector** $A_v = \frac{1}{|G|} \sum_{g \in G} A_v^g$ (with $|G| \ge 1$) and **plaquette projector** $B_p = B_{(v,p)}^1$ (independent of the starting vertex $v \in \partial p$ since conjugacy fixes $1 \in G$), **Kitaev's quantum double Hamiltonian** is

$$
H_{D(G)} = -\sum_{v \in V} A_v - \sum_{p \in P} B_p.
$$

When $G = \mathbb{Z}/2$ on the $L \times L$ square lattice on the torus with $L \ge 2$, $\mathcal{H}_e \cong \mathbb{C}^2$, $A_v = \frac{1}{2}(I + A_v^{\mathrm{toric}})$, and $B_p = \frac{1}{2}(I + B_p^{\mathrm{toric}})$, so the ground-state subspace $\{|\psi\rangle : A_v |\psi\rangle = B_p |\psi\rangle = |\psi\rangle\}$ coincides identically with the [toric code](../../../QuantumInformation/quantum-error-correction/topological-codes/toric-code.md) subspace.

## Depends on

- [Kitaev quantum double algebra D(G) and equivalence with Z(Vec_G)](kitaev-quantum-double-hopf-algebra.md)
- [Toric code](../../../QuantumInformation/quantum-error-correction/topological-codes/toric-code.md)

## Proof depends on

- [Kitaev quantum double algebra D(G) and equivalence with Z(Vec_G)](kitaev-quantum-double-hopf-algebra.md)
- [Toric code](../../../QuantumInformation/quantum-error-correction/topological-codes/toric-code.md)

## Informally uses

- [Surface codes on closed surfaces](../../../QuantumInformation/quantum-error-correction/topological-codes/surface-codes-on-closed-surfaces.md)

## Sources

- [A. Yu. Kitaev, *Fault-tolerant quantum computation by anyons*, Ann. Physics 303 (2003), 2–30, Section 5 (arXiv:quant-ph/9707021v1, Section 4)](https://doi.org/10.1016/s0003-4916(02)00018-0)
- [H. Bombin, M. A. Martin-Delgado, *Family of non-Abelian Kitaev models on a lattice: Topological condensation and confinement*, Phys. Rev. B 78 (2008), 115421, Section II](https://doi.org/10.1103/physrevb.78.115421)
