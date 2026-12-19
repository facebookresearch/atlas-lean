# Recognizing subclasses of 3-knot groups is unsolvable

Work in the PL category with locally flat embeddings. For $n \ge 0$, an $n$-knot is an $n$-sphere embedded in $S^{n+2}$, and its group is the fundamental group of the complement, considered up to isomorphism; let $\mathcal{K}_n$ be the class of groups of $n$-knots, so that $\mathcal{K}_0$ consists of the infinite [cyclic group](../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md) $\mathbb{Z}$ only. For every class $\mathcal{B}$ with $\mathcal{K}_0 \subseteq \mathcal{B} \subseteq \mathcal{K}_2$, the [recognition problem](recognition-problem-knot-group-classes.md) $\mathrm{Rec}(\mathcal{K}_3, \mathcal{B})$ is unsolvable.

## Depends on

- [Cyclic group](../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md)
- [Recognition problem for classes of finitely presented groups](recognition-problem-knot-group-classes.md)

## Proof depends on

- [Computable perfect embedding detecting triviality](computable-perfect-embedding-triviality.md)
- [Triviality of finitely presented groups is undecidable](../../../GroupTheory/presentations-and-decision-problems/isomorphism-recognition-and-search-problems/markov-properties-of-finite-presentations/triviality-of-finite-presentations-undecidable.md)

## Expansion

- Prove that the set of [finite presentations](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md) of groups in $\mathcal{K}_3$ is recursively enumerable (González-Acuña, Gordon and Simon, 2010, Section 2, Theorem 2.8).
- Prove that a [finitely presented group](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md) $G$ lies in $\mathcal{K}_3$ if and only if $H_1(G) \cong \mathbb{Z}$, $H_2(G) = 0$ and $G$ is the normal closure of one of its elements (used without proof in González-Acuña, Gordon and Simon, 2010, Section 2, Theorem 2.1, citing Kervaire).
- Prove that if a group $K$ has [commutator subgroup](../../../GroupTheory/commutators-and-engel-conditions/commutator-subgroup.md) $K'$ with $H_1(K'; \mathbb{Q}) = 0$ and $H_2(K'; \mathbb{Q}) \neq 0$, then $K \notin \mathcal{K}_2$ (used without proof in González-Acuña, Gordon and Simon, 2010, Section 3, proof of Theorem 3.6, citing Farber, Hillman and Milnor).
- Prove that there is a computable function that takes a [finite presentation](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md) of a group $G$ and produces a [finite presentation](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md) of a group $K \in \mathcal{K}_3$ with $K \cong \mathbb{Z}$ if $G$ is trivial and $K \notin \mathcal{K}_2$ if $G$ is nontrivial (González-Acuña, Gordon and Simon, 2010, Section 3, Theorem 3.6).

## Sources

- F. González-Acuña, C. McA. Gordon and J. Simon, *Unsolvable problems about higher-dimensional knots and related groups*, Enseign. Math. (2) 56 (2010), no. 1, 143–171, https://doi.org/10.4171/LEM/56-1-5, read in the copy arXiv:0908.4009v1: the classes are defined in Section 2, and the statement is Corollary 3.7 in Section 3.
