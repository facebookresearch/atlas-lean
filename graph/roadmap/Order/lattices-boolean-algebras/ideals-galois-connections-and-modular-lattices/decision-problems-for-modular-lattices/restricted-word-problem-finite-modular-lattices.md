# The restricted word problem is unsolvable for finite modular lattices with subspace lattices of unbounded dimension

For any class of finite modular lattices containing subspace lattices of arbitrarily large finite dimension, there is a finite lattice presentation for which no algorithm decides which relations it implies in the class.

**Setting (Herrmann).** A finite *presentation* $(\Pi, \bar c)$ consists of generator symbols $\bar c = (c_1, \ldots, c_n)$ and finitely many relations $t(\bar c) = s(\bar c)$ between lattice terms. A *model* of $\Pi$ in a lattice $A$ is a tuple $\bar a$ in $A$ satisfying all relations of $\Pi$. For a class $\mathcal C$ of lattices, a relation $\rho(\bar c)$ is a *consequence* of $\Pi$ in $\mathcal C$ if every model of $\Pi$ in a member of $\mathcal C$ satisfies $\rho$. The *restricted word problem* for $\mathcal C$ is *unsolvable* if there is a finite presentation $\Pi$ such that no algorithm decides, for every relation $\rho(\bar c)$, whether $\rho$ is a consequence of $\Pi$ in $\mathcal C$.

**Theorem (Herrmann).** Let $\mathcal C$ be a class of finite [modular lattices](../modularity-of-a-lattice/modular-lattice.md) such that for every $d \in \mathbb N$ some [subspace lattice](../../../../Algebra/modules/submodule.md) $\mathrm L(V_d)$ of a vector space $V_d$ over a division ring $F_d$ with $\dim V_d \ge d$ belongs to $\mathcal C$. Then the restricted word problem for $\mathcal C$ is unsolvable (Corollary 9.1 of the source).

The number of generators of the presentation can be reduced to $5$. In particular this holds for the class of all finite modular lattices and for the class of all subspace lattices of finite vector spaces.

## Depends on

- [Modular lattice](../modularity-of-a-lattice/modular-lattice.md)
- [Submodule](../../../../Algebra/modules/submodule.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Von Neumann frames in modular lattices](von-neumann-frame.md)
- [The group of a 4-frame in a modular lattice](group-of-a-four-frame.md): the units are $R^*(\Phi,L)=G_{13}$.
- [Group elements give units of the canonical 4-frame](group-elements-as-frame-units.md)
- [Group-ring submodule lattices embed into subspace lattices](group-ring-submodule-embedding.md)

## Expansion

The undecidability input is Slobodskoi's theorem on the restricted word problem for finite groups, quoted as Theorem 1.1 by Herrmann. The reduction adjoins a $4$-frame and one lattice generator per group generator. The frame and frame-group pages give the frame relations and the unit membership equations, but the translation still needs the coordinate-ring construction, lattice terms for multiplication and inversion, and a proof that translating group relators and query words with identity $c_{13}$ preserves consequences in every finite modular-lattice model. In the coordinates of Section 5.1, the join with $a_1$ in the unit membership test is $a_1\vee a_3$, not the $a_1\vee a_2$ printed in Section 9.

For the reverse direction, the group-ring pages give the proposed units and the submodule lattice embedding in dimension $4|G|$. The remaining step is to show that the coordinate units faithfully interpret the finite group, so the assigned relators hold and the translated query still fails. Taking $F$ to be the coefficient division ring of an available subspace lattice of dimension at least $4|G|$, one then places that countermodel in the interval of subspaces below a $4|G|$-dimensional subspace, preserving joins and meets.

The five-generator bound also requires the equivalence of the $m$-frame presentation, for $m\ge 3$, with a four-generator presentation cited in Section 9, and the argument that frame perspectivities pack the group generators into one additional lattice generator and recover each of them.

## Sources

- Christian Herrmann, "On the equational theory of finite modular lattices", *Order* 42(3), 2025, pp. 755–784, doi:[10.1007/s11083-025-09707-y](https://doi.org/10.1007/s11083-025-09707-y); read as arXiv:2406.04237v5, <https://arxiv.org/abs/2406.04237v5>, whose numbering is used: Theorem 1.1 in Section 1, the definitions of presentations, consequences and the restricted word problem in Subsection 2.1, and Corollary 9.1 with the reduction preceding it in Section 9 ("Remarks").
