# Undecidability from a centralizer-small element

This page is about finitely generated 2-step nilpotent groups. It asks what one element with the smallest possible centralizer implies for the integers inside the group, and for deciding whether a finite system of equations over the group has a solution.

For a group $G$, the *Diophantine problem* $\mathcal{D}(G)$ asks, given a finite system of equations in variables with constants from $G$ (written as words in a fixed finite generating set), whether the system has a solution in $G$. The group $G$ is *2-step nilpotent* if every commutator $[x, y] = x^{-1}y^{-1}xy$ lies in its center, that is, $[[x, y], z] = 1$ for all $x, y, z \in G$. The *center* $Z(G)$ is the set of elements of $G$ that commute with every element of $G$. The *centralizer* $C_G(g)$ of $g \in G$ is the set of elements of $G$ that commute with $g$. An element $g$ of $G$ is *centralizer-small* if its centralizer is $C_G(g) = \{g^t z : t \in \mathbb{Z},\ z \in Z(G)\}$ and $C_G(g)/Z(G)$ is infinite cyclic. Here $\mathbb{Z}$ is the ring of integers with addition and multiplication. A structure $\mathcal{A}$ is *interpretable in $G$ by finite systems of equations* if, for some $k$, there are a set $X \subseteq G^k$, an equivalence relation $\sim$ on $X$ and a bijection from $X/{\sim}$ onto $\mathcal{A}$ such that $X$, $\sim$ and the preimages of the graphs of the operations of $\mathcal{A}$ are each the projection of the solution set of a finite system of equations over $G$.

**Theorem (Garreta, Miasnikov and Ovchinnikov).** If $G$ is a finitely generated 2-step nilpotent group with a centralizer-small element, then the ring $\mathbb{Z}$ is interpretable in $G$ by finite systems of equations, and $\mathcal{D}(G)$ is undecidable.

## Depends on

- [Group](../../group-basics/group.md)
- [Center of a group](../../group-basics/group-center.md)
- [Centralizer subgroups](../../subgroup-embedding/lattices-of-centralizers/is-centralizer.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Solution set of a system of equations](../equationally-noetherian-groups/solutions-2.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)

## Expansion

If a structure $\mathcal{A}$ is interpretable in $\mathcal{M}$ by finite systems of equations, then $\mathcal{D}(\mathcal{A})$ reduces to $\mathcal{D}(\mathcal{M})$ (Corollary 2.10 of arXiv:1612.01242v4). $\mathcal{D}(\mathbb{Z})$ is undecidable by the Davis–Putnam–Robinson–Matiyasevich theorem. In a finitely generated 2-step nilpotent group with a centralizer-small element, the largest ring of scalars of the commutator map is $\mathbb{Z}$ (Theorem 3.4), and it is interpretable by equations, which gives the theorem.

## Sources

- A. Garreta, A. Miasnikov and D. Ovchinnikov, "Full rank presentations and nilpotent groups: structure, Diophantine problem, and genericity", *Journal of Algebra* 556 (2020), 1–34, doi:10.1016/j.jalgebra.2020.01.030; read as arXiv:1612.01242v4, <https://arxiv.org/abs/1612.01242v4>: Theorem 3.5, in the numbering of arXiv:1612.01242v4.
