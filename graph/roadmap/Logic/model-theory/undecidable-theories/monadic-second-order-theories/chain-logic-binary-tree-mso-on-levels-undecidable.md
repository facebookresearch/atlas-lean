# Chain logic of the binary tree with MSO on tree levels is undecidable

The chain theory of the binary tree with the equal-level relation, extended by monadic second-order quantification over subsets of a single tree level, is undecidable, although the chain theory with the equal-level relation alone is decidable.

**Theorem (Spelten, Thomas and Winter).** Let $\mathcal{M}_2 = (\{0,1\}, \{0\}, \{1\})$, so that $\mathcal{M}^\#_{2,E}$ is the binary tree with the [equal-level relation](../tree-iterations-with-the-equal-level-relation.md). The chain theory of $\mathcal{M}^\#_{2,E}$ with MSO on tree levels is undecidable (Theorem 14).

Here set quantifiers range over chains (subsets of paths), and in addition over arbitrary subsets of one level $\{v \in \{0,1\}^* : |v| = n\}$. With MSO only on siblings instead of whole levels the theory is decidable (Theorem 12).

## Depends on

- [Tree iterations with the equal-level relation](../tree-iterations-with-the-equal-level-relation.md)
- [Monadic second-order logic of two successors](../../../../TheoryOfComputation/omega-automata-and-games/automata-on-infinite-trees/monadic-second-order-logic-of-two-successors.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The weak monadic second-order theory of the binary tree with the equal-level relation is undecidable](wmso-of-binary-tree-with-equal-level-is-undecidable.md)
- [Finite sets of the binary tree are coded by subsets of a later level](finite-sets-coded-by-subsets-of-a-later-level.md)

## Proof sketch

Weak monadic second-order logic of the binary tree with the equal-level relation is interpretable in the chain theory with MSO on tree levels, by coding each finite set with a subset of a level beyond all its elements; that weak monadic theory is undecidable.

## Sources

- Alex Spelten, Wolfgang Thomas and Sarah Winter, "Trees over infinite structures and path logics with synchronization", in *Proceedings 13th International Workshop on Verification of Infinite-State Systems (INFINITY 2011)*, Electronic Proceedings in Theoretical Computer Science 73, 2011, pp. 20–34, doi:10.4204/EPTCS.73.5; read as arXiv:1111.3107v1, <https://arxiv.org/abs/1111.3107v1>: Theorems 12 and 14 and Section 5 of arXiv:1111.3107v1.
