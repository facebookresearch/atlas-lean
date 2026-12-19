# Recognizing subclasses of surface groups in S4 is unsolvable

Work in the PL category with locally flat embeddings. For $n \ge 0$, an $n$-knot is an $n$-sphere embedded in $S^{n+2}$, and its group is the fundamental group of the complement, considered up to isomorphism; let $\mathcal{K}_n$ be the class of groups of $n$-knots, so that $\mathcal{K}_0$ consists of the infinite [cyclic group](../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md) $\mathbb{Z}$ only. Let $\mathcal{S}$ be the class of fundamental groups of complements of [closed](../../manifolds-geometric-topology/closed-topological-manifold.md) [orientable](../../algebraic-topology/orientation-duality/homological-orientation.md) surfaces embedded in $S^4$, considered up to isomorphism. For every class $\mathcal{B}$ with $\mathcal{K}_0 \subseteq \mathcal{B} \subseteq \mathcal{K}_3$, the [recognition problem](recognition-problem-knot-group-classes.md) $\mathrm{Rec}(\mathcal{S}, \mathcal{B})$ is unsolvable.

## Depends on

- [Closed manifold, not required to be connected](../../manifolds-geometric-topology/closed-topological-manifold.md)
- [R-orientation of a topological manifold](../../algebraic-topology/orientation-duality/homological-orientation.md)
- [Cyclic group](../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md)
- [Recognition problem for classes of finitely presented groups](recognition-problem-knot-group-classes.md)

## Proof depends on

- [Computable perfect embedding detecting triviality](computable-perfect-embedding-triviality.md)
- [Triviality of finitely presented groups is undecidable](../../../GroupTheory/presentations-and-decision-problems/isomorphism-recognition-and-search-problems/markov-properties-of-finite-presentations/triviality-of-finite-presentations-undecidable.md)

## Expansion

- Prove that the set of [finite presentations](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md) of groups in $\mathcal{S}$ is recursively enumerable (González-Acuña, Gordon and Simon, 2010, Section 2, Theorem 2.8).
- Prove that a [finitely presented group](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md) $G$ lies in $\mathcal{S}$ if and only if $H_1(G) \cong \mathbb{Z}$ and $G$ has a Wirtinger presentation, that is, a [finite presentation](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md) in which every relator has the form $x_i^{-1} w^{-1} x_j w$ for generators $x_i, x_j$ and a word $w$ (used without proof in González-Acuña, Gordon and Simon, 2010, Section 2, Theorem 2.3, citing Simon).
- Prove that there is a computable function that takes a [finite presentation](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md) of a group $G$ and produces a [finite presentation](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md) of a group $K \in \mathcal{S}$ with $K \cong \mathbb{Z}$ if $G$ is trivial and $K \notin \mathcal{K}_3$ if $G$ is nontrivial (González-Acuña, Gordon and Simon, 2010, Section 3, Theorem 3.8).

## Sources

- F. González-Acuña, C. McA. Gordon and J. Simon, *Unsolvable problems about higher-dimensional knots and related groups*, Enseign. Math. (2) 56 (2010), no. 1, 143–171, https://doi.org/10.4171/LEM/56-1-5, read in the copy arXiv:0908.4009v1: the classes are defined in Section 2, and the statement is Corollary 3.9 in Section 3.
