# Basis lemma for quantifier-free types over tree grammars

The tuples selected by a quantifier-free type on the trees of a tree grammar are determined by a subset of their coordinates, and the number of such tuples grows exactly as a power of the tree size given by the size of that subset.

Let $\mathcal{T}$ be a [tree grammar](tree-grammar.md), whose trees are regarded as structures through their [Simon structure](simon-structure-of-a-tree.md). A *quantifier-free type* is a quantifier-free formula $\varphi(x_1, \dots, x_\ell)$ over this vocabulary such that every quantifier-free formula with the same free variables is either implied by $\varphi$ or inconsistent with it; the types considered are those that arise by taking a tree of the grammar and describing the quantifier-free formulas satisfied by a tuple of $\ell$ distinguished nodes. The *growth rate* of $\varphi$ is the function that maps $n \in \{1, 2, \dots\}$ to the maximal number of tuples selected by $\varphi$ in a tree of $\mathcal{T}$ of size at most $n$.

The source does not name its measure of the size of a tree. Since the trees of a tree grammar have bounded height and every inner node has a child, the number of nodes and the number of leaves differ by at most a constant factor, so a growth rate $\Theta(n^k)$ is the same for either measure.

**Lemma (Basis lemma, Bojańczyk).** For every quantifier-free type $\varphi(x_1, \dots, x_\ell)$ over the vocabulary of $\mathcal{T}$ there is a subset $X \subseteq \{x_1, \dots, x_\ell\}$ of the free variables, a *basis*, such that:

1. the variables in $X$ *span* all variables: for every tree $t \in \mathcal{T}$, if two tuples selected by $\varphi$ in $t$ agree on the variables of $X$, then they are equal;
2. the variables in $X$ are *independent*: the growth rate of $\varphi$ is $\Theta(n^k)$, where $k = |X|$.

## Depends on

- [Simon structure of a tree](simon-structure-of-a-tree.md)
- [Tree grammar](tree-grammar.md)

## Proof depends on

- [Simon structure of a tree](simon-structure-of-a-tree.md)
- [Tree grammar](tree-grammar.md)

## Sources

- M. Bojańczyk, "On the growth rates of polyregular functions", LICS 2023, 1–13, [doi:10.1109/LICS56636.2023.10175808](https://doi.org/10.1109/LICS56636.2023.10175808); read in the author's version [arXiv:2212.11631v3](https://arxiv.org/abs/2212.11631v3), whose numbering is cited here: Section 2.3, Example 1 and Lemma 2.7 (the quantifier-free types and the growth rate of a type), and Appendix B (the proof by a syntactic analysis of skeletons and their dependency graphs).
