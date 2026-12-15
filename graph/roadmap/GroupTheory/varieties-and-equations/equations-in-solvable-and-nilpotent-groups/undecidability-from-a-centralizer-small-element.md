# Undecidability from a centralizer-small element

For a group $G$, the *Diophantine problem* $\mathcal{D}(G)$ asks, given a finite system of equations in variables with constants from $G$ (written as words in a fixed finite generating set), whether the system has a solution in $G$. The group $G$ is *[2-step](../../commutators-and-engel-conditions/criteria-for-nilpotency/central-series-and-nilpotent-groups/nilpotency-class.md) [nilpotent](../../commutators-and-engel-conditions/nilpotent-group.md)* if every commutator $[x, y] = x^{-1}y^{-1}xy$ lies in its [center](../../group-basics/group-center.md), that is, $[[x, y], z] = 1$ for all $x, y, z \in G$. The *center* $Z(G)$ is the set of elements of $G$ that commute with every element of $G$. The *[centralizer](../../conjugacy-classes/conjugation-and-the-class-equation/centralizer.md)* $C_G(g)$ of $g \in G$ is the set of elements of $G$ that commute with $g$. An element $g$ of $G$ is *centralizer-small* if its centralizer is $C_G(g) = \{g^t z : t \in \mathbb{Z},\ z \in Z(G)\}$ and $C_G(g)/Z(G)$ is infinite cyclic. Here $\mathbb{Z}$ is the ring of integers with addition and multiplication. A structure $\mathcal{A}$ is *interpretable in $G$ by finite systems of equations* if, for some $k$, there are a set $X \subseteq G^k$, an equivalence relation $\sim$ on $X$ and a bijection from $X/{\sim}$ onto $\mathcal{A}$ such that $X$, $\sim$ and the preimages of the graphs of the operations of $\mathcal{A}$ are each the projection of the solution set of a finite system of equations over $G$.

If $G$ is a [finitely generated](../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md) 2-step nilpotent group with a centralizer-small element, then the ring $\mathbb{Z}$ is interpretable in $G$ by finite systems of equations, and $\mathcal{D}(G)$ is undecidable.

## Depends on

- [Group](../../group-basics/group.md)
- [Center of a group](../../group-basics/group-center.md)
- [Centralizer of a subset of a group](../../conjugacy-classes/conjugation-and-the-class-equation/centralizer.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Solution set of a system of equations](../equationally-noetherian-groups/solutions-2.md)
- [Nilpotent group](../../commutators-and-engel-conditions/nilpotent-group.md)
- [Nilpotency class](../../commutators-and-engel-conditions/criteria-for-nilpotency/central-series-and-nilpotent-groups/nilpotency-class.md)
- [Finitely generated group](../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)

## Expansion

- Define rings of scalars of a finitely generated 2-step nilpotent group (Garreta, Miasnikov and Ovchinnikov 2020, Section 3, definition before Fact 3.1).
- Define the largest ring of scalars of a 2-step nilpotent group (Garreta, Miasnikov and Ovchinnikov 2020, Section 3, definition before Fact 3.1).
- Prove that the largest ring of scalars of a finitely generated 2-step nilpotent group $G$ is interpretable in $G$ by finite systems of equations (used without proof in Garreta, Miasnikov and Ovchinnikov 2020, Fact 3.1, citing "Diophantine problems in solvable groups").
- Prove that if $G$ is a finitely generated 2-step nilpotent group with a centralizer-small element, then the largest ring of scalars of $G$ is isomorphic to $\mathbb{Z}$ (Garreta, Miasnikov and Ovchinnikov 2020, Theorem 3.4).
- Prove that if $\mathcal{A}$ is interpretable in $\mathcal{M}$ by finite systems of equations, then $\mathcal{D}(\mathcal{A})$ is reducible to $\mathcal{D}(\mathcal{M})$, and if $\mathcal{D}(\mathcal{A})$ is undecidable, then $\mathcal{D}(\mathcal{M})$ is undecidable (Garreta, Miasnikov and Ovchinnikov 2020, Corollary 2.10).
- Prove that if $\mathcal{A}_1$ is interpretable in $\mathcal{A}_2$ by finite systems of equations and $\mathcal{A}_2$ is interpretable in $\mathcal{A}_3$ by finite systems of equations, then $\mathcal{A}_1$ is interpretable in $\mathcal{A}_3$ by finite systems of equations (Garreta, Miasnikov and Ovchinnikov 2020, Corollary 2.11).

## Sources

- A. Garreta, A. Miasnikov and D. Ovchinnikov, "Full rank presentations and nilpotent groups: structure, Diophantine problem, and genericity", *Journal of Algebra* 556 (2020), 1–34, doi:10.1016/j.jalgebra.2020.01.030; read as arXiv:1612.01242v4, <https://arxiv.org/abs/1612.01242v4>: Theorem 3.5; Definition 3.2, Section 3, definition before Fact 3.1, Fact 3.1, Theorem 3.4 and Corollaries 2.10 and 2.11.
- A. Garreta, A. Miasnikov and O. Ovchinnikov, "Diophantine problems in solvable groups", *Bulletin of Mathematical Sciences* (to appear), December 2018.
