# Lieb's theorem on the ground-state spin of the half-filled Hubbard model

For the repulsive Hubbard model at half filling on a connected bipartite graph with an even number of sites, the ground state is unique up to the $(2S+1)$-fold spin degeneracy and has total spin $S=\frac12\big||V_+|-|V_-|\big|$, the imbalance between the two sublattices.

Let $G=(V,E)$ be a finite connected graph with $|V|$ even and a bipartition $V=V_+\sqcup V_-$ such that every edge joins $V_+$ to $V_-$. Let $t=(t_{xy})_{x,y\in V}$ be a real symmetric matrix with $t_{xy}\ne0$ if $\{x,y\}\in E$ and $t_{xy}=0$ otherwise (in particular $t_{xx}=0$), and let $U>0$. On the fermionic Fock space over $\ell^2(V)\otimes\mathbb C^2$, with annihilation operators $c_{x\sigma}$, $\sigma\in\{\uparrow,\downarrow\}$, obeying the canonical anticommutation relations, and $n_{x\sigma}=c^\dagger_{x\sigma}c_{x\sigma}$, set

$$H=\sum_{\sigma\in\{\uparrow,\downarrow\}}\sum_{x,y\in V}t_{xy}\,c^\dagger_{x\sigma}c_{y\sigma}+U\sum_{x\in V}n_{x\uparrow}n_{x\downarrow}.$$

Let $\vec S=\frac12\sum_{x}\sum_{\sigma,\tau}c^\dagger_{x\sigma}\vec\sigma_{\sigma\tau}c_{x\tau}$ be the total spin, with Pauli matrices $\vec\sigma$. Restrict $H$ to the $N$-particle subspace with $N=|V|$ (half filling). Then the ground-state eigenspace of this restriction has dimension $2S+1$ and consists of eigenvectors of $\vec S^{\,2}$ with eigenvalue $S(S+1)$, where

$$S=\tfrac12\big||V_+|-|V_-|\big|.$$

The signs of the $t_{xy}$ do not matter, and the conclusion fails in general without bipartiteness, connectedness or $U>0$.

## Context

Research level. With $t_{xy}=\beta<0$ on the bonds of a conjugated hydrocarbon, $H$ is the Hubbard model of its $\pi$ electrons on the alternant carbon skeleton, and the theorem proves the Ovchinnikov rule for ground-state spin: trimethylenemethane ($|V_+|=3$, $|V_-|=1$) has a triplet ground state, while benzene ($3$ and $3$) has a singlet. The theorem is non-perturbative and holds for every $U>0$.

## Depends on

- [Canonical anticommutation relations](../finite-fermionic-fock-space/canonical-anticommutation-relations.md)
- [Fermionic creation and annihilation operators](../finite-fermionic-fock-space/fermionic-creation-and-annihilation-operators.md)

## Proof depends on

- [Canonical anticommutation relations](../finite-fermionic-fock-space/canonical-anticommutation-relations.md)
- [Fermionic creation and annihilation operators](../finite-fermionic-fock-space/fermionic-creation-and-annihilation-operators.md)

## Expansion

$H$ commutes with each component of $\vec S$, so it suffices to work in the sector $S_z=0$ when $S$ is an integer, which holds since $|V|$ is even. Lieb's argument: the partial particle–hole transformation $c_{x\downarrow}\mapsto\varepsilon_x c^\dagger_{x\downarrow}$, with $\varepsilon_x=\pm1$ on $V_\pm$, maps the half-filled repulsive model to an attractive model ($-U$) in which spin and charge are exchanged, and spin-reflection positivity shows that the attractive ground state is unique in the relevant sector and has a strictly positive coefficient matrix in a product basis. Uniqueness in the $S_z=0$ sector holds for all $U>0$ and all admissible $t$, so the spin is constant along a path of parameters; it is identified with $\frac12||V_+|-|V_-||$ by comparison with a case where it is known, for instance the large-$U$ limit, governed by the Heisenberg antiferromagnet on $G$, for which the Lieb–Mattis theorem gives this spin. A good expansion adds pages for the Hubbard Hamiltonian on finite Fock space, total spin operators, the particle–hole transformation, spin-reflection positivity (positive semidefinite matrix argument), the Perron–Frobenius type uniqueness lemma, and the Lieb–Mattis theorem.

## Sources

- Elliott H. Lieb, *Two theorems on the Hubbard model*, Physical Review Letters 62 (10) (1989) 1201–1204, the second of its two theorems (the repulsive case on a bipartite lattice at half filling; the abstract states the ground-state spin $\frac12\big||B|-|A|\big|$ for sublattices $A$, $B$ and the uniqueness of the ground state), <https://doi.org/10.1103/physrevlett.62.1201>.
