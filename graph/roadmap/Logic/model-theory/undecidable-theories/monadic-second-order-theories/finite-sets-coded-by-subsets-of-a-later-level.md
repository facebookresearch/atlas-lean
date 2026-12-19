# Finite sets of the binary tree are coded by subsets of a later level

Every finite set of nodes of the binary tree lying before a level $L$ is coded injectively by a subset of level $L$, in a way definable in first-order logic, so weak monadic second-order logic with the equal-level relation is interpretable in first-order logic with quantification over subsets of levels.

For a level $L = \{v \in \{0, 1\}^* : |v| = n\}$ and a node $v$ with $|v| < n$, let $v'$ be the unique node of $L$ in $v10^*$, the leftmost descendant on level $L$ of the right child of $v$.

**Lemma (Spelten, Thomas and Winter, after Potthoff and Thomas).** The map $v \mapsto v'$ is injective and first-order definable in $(\{0, 1\}^*, S_0, S_1, \preceq, E)$ given the level $L$, and the left and right successor relations on the nodes before $L$ translate into first-order definable relations on $L$. Consequently the weak monadic second-order theory of the binary tree with the [equal-level relation](../tree-iterations-with-the-equal-level-relation.md) $E$ is interpretable in the first-order theory of $(\{0, 1\}^*, S_0, S_1, \preceq, E)$ extended by quantification over subsets of single levels.

## Depends on

- [Tree iterations with the equal-level relation](../tree-iterations-with-the-equal-level-relation.md)
- [Monadic second-order logic of two successors](../../../../TheoryOfComputation/omega-automata-and-games/automata-on-infinite-trees/monadic-second-order-logic-of-two-successors.md)

## Proof depends on

None.

## Proof sketch

Following an idea of Potthoff and Thomas, finite sets of nodes above a level $L$ are coded by subsets of level $L$: a node $v$ before level $L$ is mapped to the unique node $v'$ of level $L$ in $v10^*$, the leftmost descendant of the right child of $v$. This map is injective and first-order definable given $L$, and the left and right successor relations translate to first-order definable relations on level $L$. Hence an existential quantifier over finite sets is simulated by one over subsets of a level beyond all elements of the set.

## Sources

- Alex Spelten, Wolfgang Thomas and Sarah Winter, "Trees over infinite structures and path logics with synchronization", in *Proceedings 13th International Workshop on Verification of Infinite-State Systems (INFINITY 2011)*, Electronic Proceedings in Theoretical Computer Science 73, 2011, pp. 20–34, doi:10.4204/EPTCS.73.5; read as arXiv:1111.3107v1, <https://arxiv.org/abs/1111.3107v1>: the proof of Theorem 14 (Figure 1).
- A. Potthoff and W. Thomas, "Regular tree languages without unary symbols are star-free", in *Fundamentals of Computation Theory (FCT 1993)*, as cited by the first source for the coding.
