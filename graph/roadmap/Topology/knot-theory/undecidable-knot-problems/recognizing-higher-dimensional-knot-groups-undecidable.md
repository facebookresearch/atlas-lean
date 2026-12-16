# Recognizing subclasses of higher-dimensional knot groups is algorithmically unsolvable

For the nested classes of groups of $n$-knots for $n \le 3$, of surface knots in $S^4$ and in simply connected $4$-manifolds, and of all finitely presented groups, membership of a finitely presented group from a larger class in a smaller one is undecidable whenever the larger class contains the $3$-knot groups.

Work in the PL category with locally flat embeddings. An $n$-knot is an $n$-sphere $\Sigma^n$ embedded in $S^{n+2}$, and its group is the fundamental group of $S^{n+2} \setminus \Sigma^n$; the group is considered up to isomorphism. Let $\mathcal{K}_n$ be the class of groups of $n$-knots; let $\mathcal{S}$, respectively $\mathcal{M}$, be the class of fundamental groups of complements of closed orientable surfaces embedded in $S^4$, respectively in a simply connected $4$-manifold; and let $\mathcal{G}$ be the class of all finitely presented groups. Then $\mathcal{K}_0 \subsetneq \mathcal{K}_1 \subsetneq \mathcal{K}_2 \subsetneq \mathcal{K}_3 \subsetneq \mathcal{S} \subsetneq \mathcal{M} \subsetneq \mathcal{G}$, $\mathcal{K}_0$ consists of the infinite cyclic group only, and $\mathcal{K}_n = \mathcal{K}_3$ for every $n > 3$, so the list covers the groups of $n$-knots in every dimension.

**Theorem (González-Acuña–Gordon–Simon).** Let $\mathcal{A}$ and $\mathcal{B}$ be members of $\{\mathcal{K}_0, \mathcal{K}_1, \mathcal{K}_2, \mathcal{K}_3, \mathcal{S}, \mathcal{M}, \mathcal{G}\}$ with $\mathcal{B} \subsetneq \mathcal{A}$ and $\mathcal{A} \supseteq \mathcal{K}_3$. Then there is no algorithm that decides, given a finite presentation of a group $G$ in $\mathcal{A}$, whether $G$ is in $\mathcal{B}$.

Conventions: the input is promised to present a group in $\mathcal{A}$. The case $\mathcal{A} = \mathcal{K}_3$, $\mathcal{B} = \mathcal{K}_0$ says that one cannot decide whether a $3$-knot group is infinite cyclic, so the isomorphism problem for $\mathcal{K}_3$ and the classes containing it is unsolvable. For $\mathcal{A} = \mathcal{K}_1$, $\mathcal{B} = \mathcal{K}_0$ an algorithm exists by Haken's theorem, and the authors conjecture the theorem for $\mathcal{A} = \mathcal{K}_2$. The same paper shows that every finitely presented group embeds in a $3$-knot group, so there are $3$-knot groups with unsolvable word problem.

## Depends on

- [Closed manifold, not required to be connected](../../manifolds-geometric-topology/closed-topological-manifold.md)
- [R-orientation of a topological manifold](../../algebraic-topology/orientation-duality/homological-orientation.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Knot group](../knot-groups/knot-group.md)
- [Recognition problem for classes of finitely presented groups](recognition-problem-knot-group-classes.md)

## Proof depends on

- [Recognizing subclasses of 3-knot groups is unsolvable](recognition-k3-subclasses-unsolvable.md)
- [Recognizing subclasses of surface groups in S4 is unsolvable](recognition-s-subclasses-unsolvable.md)
- [Triviality of finitely presented groups is undecidable](../../../GroupTheory/presentations-and-decision-problems/isomorphism-recognition-and-search-problems/markov-properties-of-finite-presentations/triviality-of-finite-presentations-undecidable.md)

## Expansion

- Prove that a [finitely presented group](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md) $G$ lies in $\mathcal{S}$ if and only if $H_1(G) \cong \mathbb{Z}$ and $G$ has an element $t$ whose normal closure is $G$ and whose Pontrjagin products $t \wedge c$ with the elements $c$ of its [centralizer](../../../GroupTheory/conjugacy-classes/conjugation-and-the-class-equation/centralizer.md) fill $H_2(G)$ (used without proof in González-Acuña, Gordon and Simon, 2010, Section 2, Theorem 2.2, citing Simon).
- Prove that the set of [finite presentations](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md) of groups in $\mathcal{M}$ is recursively enumerable (González-Acuña, Gordon and Simon, 2010, Section 2, Theorem 2.8).
- Prove that there is a computable function that takes a [finite presentation](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md) of a group $G$ and produces a [finite presentation](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md) of a group $K \in \mathcal{M}$ with $K \cong \mathbb{Z}$ if $G$ is trivial and $K \notin \mathcal{S}$ if $G$ is nontrivial (González-Acuña, Gordon and Simon, 2010, Section 3, Theorem 3.10).
- Prove that there is a finitely presented torsion-free group $U$ with two generators and unsolvable word problem (used without proof in González-Acuña, Gordon and Simon, 2010, Section 4, citing Boone and Miller).
- Prove that for such a group $U$ there is a computable function that takes a word $w$ in the generators of $U$ and produces a [finite presentation](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md) of a group $G_w$ with $G_w \cong \mathbb{Z}$ if $w$ represents the identity of $U$ and $G_w \notin \mathcal{M}$ otherwise (González-Acuña, Gordon and Simon, 2010, Section 4, Proposition 4.1).

## Sources

- F. González-Acuña, C. McA. Gordon and J. Simon, *Unsolvable problems about higher-dimensional knots and related groups*, Enseign. Math. (2) 56 (2010), no. 1, 143–171, https://doi.org/10.4171/LEM/56-1-5, read in the copy arXiv:0908.4009v1: the statement is Theorem 1.1 in Section 1; the PL locally flat conventions, the definitions of the classes, the chain of inclusions with $\mathcal{K}_n = \mathcal{K}_3$ for $n > 3$, and Kervaire's and Simon's characterizations (Theorems 2.1–2.3) are in Section 2 ("Classes of knot groups"); the constructions are Proposition 3.1 and Addendum 3.2 in Section 3, with the proof in Sections 3 and 4 (Section 4 treats the pair $(\mathcal{G}, \mathcal{M})$); the embedding of every finitely presented group in a $3$-knot group is Theorem 3.6, with the $3$-knot groups with unsolvable word problem as Corollary 3.5; and the remarks on special cases are in the introduction.
