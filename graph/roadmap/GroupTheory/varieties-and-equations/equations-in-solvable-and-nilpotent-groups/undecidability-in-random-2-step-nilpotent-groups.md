# Undecidability in random 2-step nilpotent groups

This page is about $\tau_2$-groups, the finitely generated torsion-free 2-step nilpotent groups, chosen at random through presentations with random commutator exponents. It asks whether, as the exponents grow, an algorithm can decide if a finite system of equations over such a group has a solution.

For a group $G$, the *Diophantine problem* $\mathcal{D}(G)$ asks, given a finite system of equations in variables with constants from $G$ (written as words in a fixed finite generating set), whether the system has a solution in $G$. A *$\tau_2$-group* is a finitely generated, torsion-free, 2-step nilpotent group, that is, one in which every commutator $[x, y] = x^{-1}y^{-1}xy$ commutes with every element. In a presentation, $[A, C] = [C, C] = 1$ stands for the relations $[a_i, c_j] = 1$ and $[c_k, c_r] = 1$ for all indices $i, j, k, r$. A property of the random group $G$ below holds *asymptotically almost surely as $\ell \to \infty$* if the probability that $G$ has it tends to $1$ as $\ell \to \infty$. Here $\mathbb{Z}$ is the ring of integers with addition and multiplication. A structure $\mathcal{A}$ is *definable in $G$ by finite systems of equations* if, for some $k$, there is an injective map $\phi$ from $\mathcal{A}$ into $G^k$ such that the image of $\phi$ and the images under $\phi$ of the graphs of the operations of $\mathcal{A}$ are each the projection of the solution set of a finite system of equations over $G$.

**Theorem (Garreta, Miasnikov and Ovchinnikov).** Fix $n, m$ with $m \ge n - 1 \ge 1$, and choose a $\tau_2$-group $G = \langle a_1, \dots, a_n, c_1, \dots, c_m \mid [a_i, a_j] = \prod_{t=1}^{m} c_t^{\lambda_{t,i,j}}\ (1 \le i < j \le n),\ [A, C] = [C, C] = 1 \rangle$ by choosing the integers $\lambda_{t,i,j}$ uniformly with $|\lambda_{t,i,j}| \le \ell$. Then, asymptotically almost surely as $\ell \to \infty$, $\mathbb{Z}$ is definable in $G$ by finite systems of equations and $\mathcal{D}(G)$ is undecidable.

## Depends on

- [Group](../../group-basics/group.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Solution set of a system of equations](../equationally-noetherian-groups/solutions-2.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)

## Expansion

If a structure $\mathcal{A}$ is definable in $\mathcal{M}$ by finite systems of equations, then $\mathcal{D}(\mathcal{A})$ reduces to $\mathcal{D}(\mathcal{M})$. $\mathcal{D}(\mathbb{Z})$ is undecidable by the Davis–Putnam–Robinson–Matiyasevich theorem. Call an element $g$ of $G$ *centralizer-small* if the elements commuting with $g$ are exactly the products $g^t z$ with $t \in \mathbb{Z}$ and $z$ in the center $Z(G)$. For random $\tau_2$-groups all the $a_k$ are centralizer-small and pairwise non-commuting asymptotically almost surely. $\mathbb{Z}$ is definable by equations whenever two non-commuting centralizer-small elements exist (Theorem 3.2 of arXiv:1612.02651v1).

## Sources

- A. Garreta, A. Miasnikov and D. Ovchinnikov, "Random nilpotent groups, polycyclic presentations, and Diophantine problems", *Groups Complexity Cryptology*, 2017, doi:10.1515/gcc-2017-0007; read as arXiv:1612.02651v1, <https://arxiv.org/abs/1612.02651v1>: Theorem 4.8, in the numbering of arXiv:1612.02651v1.
