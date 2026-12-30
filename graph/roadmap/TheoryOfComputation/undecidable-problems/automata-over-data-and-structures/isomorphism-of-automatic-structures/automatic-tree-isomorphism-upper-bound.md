# Isomorphism of automatic trees of height at most n lies in Π⁰₂ₙ₋₃

Whether two automatic trees of height at most $n$ are isomorphic is decidable for $n = 1$, and for $n \ge 2$ it is expressed by a $\Pi^0_{2n-3}$ formula of arithmetic.

**Theorem.** A *tree* is a structure $(V; \le)$ where $\le$ is a partial order with a least element, its root, such that for every node $x$ the set $\{y : y \le x\}$ of its ancestors is finite and linearly ordered by $\le$. The *level* of a node $x$ is the number of nodes $y$ with $y \lt x$, and the *height* of the tree is the supremum of the levels of its nodes. For $n \ge 1$ let $\mathcal T_n$ be the class of [automatic](automatic-structure.md) trees of height at most $n$. Its isomorphism problem is the set of pairs $(P_1, P_2)$ of automatic presentations such that $S(P_1)$ and $S(P_2)$ are isomorphic and belong to $\mathcal T_n$, presentations being coded by natural numbers in a fixed effective way. This set is [decidable](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md) for $n = 1$, and for every $n \ge 2$ it belongs to the class [$\Pi^0_{2n-3}$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md) of the arithmetical hierarchy.

## Depends on

- [Automatic structure](automatic-structure.md)
- [Partially ordered set](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md)
- [Arithmetical class $\Pi_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Relations definable with infinity and modular quantifiers in automatic structures are computably FA recognizable](definable-relations-in-automatic-structures.md)

## Sources

- D. Kuske, J. Liu and M. Lohrey, "The Isomorphism Problem on Classes of Automatic Structures", in *Proceedings of the 25th Annual IEEE Symposium on Logic in Computer Science (LICS 2010)*, IEEE Computer Society, 2010, pp. 160–169, doi:[10.1109/LICS.2010.10](https://doi.org/10.1109/LICS.2010.10); read as arXiv:1001.2086v1, whose numbering is used here: Section 2, pp. 2–4 (the arithmetical hierarchy on effectively coded words, the isomorphism problem of a class of automatic structures, and the decidability of membership in the class of trees of height at most $n$), and Section 4, pp. 6–7 (trees, levels, height, the class $\mathcal T_n$, and Proposition 7 with its proof).
