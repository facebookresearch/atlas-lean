# Ribbon operators and anyonic excitations in Kitaev's quantum double model

Open ribbon operators $F_\xi^{h,g}$ in Kitaev's $D(G)$ model commute with all interior Hamiltonian projectors and transform covariantly under the local $D(G)$-actions at their endpoints. Fourier components of proper open ribbons with non-vacuum charge create definite pairs of anyonic excitations, labeled by $\mathrm{Irr}(D(G)) \simeq \mathrm{Irr}(\mathcal{Z}(\mathrm{Vec}_G))$.

Let $G$ be a finite group ($|G| \ge 1$) and consider the [Kitaev quantum double lattice Hamiltonian](kitaev-quantum-double-lattice-hamiltonian.md) $H_{D(G)}$ on an oriented cellulation $\Gamma$ of a closed oriented surface $\Sigma$. A **ribbon** $\xi$ from site $s_0 = (v_0, p_0)$ to site $s_1 = (v_1, p_1)$ is a contiguous sequence of alternating direct and dual triangles $\tau_1, \dots, \tau_m$ joining $s_0$ to $s_1$ without self-overlap. For each pair $(h, g) \in G \times G$, the **ribbon operator** $F_\xi^{h,g} \in \operatorname{End}(\mathcal{H})$ is defined recursively on concatenated ribbons $\xi = \xi_1 \xi_2$ via the dual of multiplication in $D(G)$

$$
F_{\xi_1 \xi_2}^{h, g} = \sum_{k \in G} F_{\xi_1}^{h, k} \, F_{\xi_2}^{k^{-1} h k, \, k^{-1} g},
$$

with the following elementary operators. A direct triangle projects onto edge label $g$ in the induced orientation, independently of $h$. A dual triangle acts by the oriented multiplication operator for $h$, multiplied by $\delta_{g,1}$.

**Theorem (Anyonic excitations and ribbon-operator algebra).**

1. **Interior transparency:** For any open ribbon $\xi$ with endpoints $s_0 = (v_0, p_0)$ and $s_1 = (v_1, p_1)$, $F_\xi^{h,g}$ commutes with every vertex projector $A_v$ ($v \notin \{v_0, v_1\}$) and every plaquette projector $B_p$ ($p \notin \{p_0, p_1\}$), so $F_\xi^{h,g} |\psi_{\mathrm{gs}}\rangle$ has excitations supported only at $s_0$ and $s_1$.
2. **Endpoint $D(G)$-bimodule structure:** Take a proper open ribbon containing both direct and dual triangles. Moving the local [quantum double](kitaev-quantum-double-hopf-algebra.md) operators $A_{v_0}^k, B_{s_0}^k$ at $s_0$ and $A_{v_1}^k, B_{s_1}^k$ at $s_1$ past $F_\xi^{h,g}$ changes the labels $(h,g)$ and so induces an action on the $|G|^2$-dimensional operator space $\mathcal{F}_\xi = \operatorname{span}_{\mathbb{C}}\{F_\xi^{h,g}\}$; plain left multiplication by these operators does not preserve $\mathcal{F}_\xi$ in general. With the induced action, $\mathcal{F}_\xi$ is isomorphic to the regular $D(G)$-bimodule $D(G)$, decomposing by Wedderburn–Artin as $\mathcal{F}_\xi \cong \bigoplus_{a \in \mathrm{Irr}(D(G))} V_a \otimes V_a^*$.
3. **Irreducible anyon decomposition:** For such a ribbon, transforming to the Fourier basis indexed by irreducible representations $a = ([c], \pi) \in \mathrm{Irr}(D(G))$ and matrix indices $(u, v)$ yields operators $F_\xi^{a; u, v}$ that, for non-vacuum $a$, create a particle-antiparticle pair $(a, a^*)$ at $(s_0, s_1)$. The fusion rules, braiding, and twists of these charges are governed by the modular tensor category $\mathrm{Rep}(D(G)) \simeq \mathcal{Z}(\mathrm{Vec}_G)$. Invariant traced closed ribbon operators commute with $H_{D(G)}$, so they act on $\mathcal{H}_{\mathrm{gs}}(\Sigma)$.

## Depends on

- [Kitaev quantum double algebra D(G) and equivalence with Z(Vec_G)](kitaev-quantum-double-hopf-algebra.md)
- [Kitaev quantum double lattice Hamiltonian on triangulations](kitaev-quantum-double-lattice-hamiltonian.md)
- [Commuting projectors and torus ground-state degeneracy of Kitaev D(G)](kitaev-quantum-double-commuting-projectors.md)

## Proof depends on

- [Kitaev quantum double algebra D(G) and equivalence with Z(Vec_G)](kitaev-quantum-double-hopf-algebra.md)
- [Kitaev quantum double lattice Hamiltonian on triangulations](kitaev-quantum-double-lattice-hamiltonian.md)
- [Commuting projectors and torus ground-state degeneracy of Kitaev D(G)](kitaev-quantum-double-commuting-projectors.md)

## Sources

- [A. Yu. Kitaev, *Fault-tolerant quantum computation by anyons*, Ann. Physics 303 (2003), 2–30, Section 6 (arXiv:quant-ph/9707021v1, Section 5.2)](https://doi.org/10.1016/s0003-4916(02)00018-0)
- [H. Bombin, M. A. Martin-Delgado, *Family of non-Abelian Kitaev models on a lattice: Topological condensation and confinement*, Phys. Rev. B 78 (2008), 115421, Section II](https://doi.org/10.1103/physrevb.78.115421)
