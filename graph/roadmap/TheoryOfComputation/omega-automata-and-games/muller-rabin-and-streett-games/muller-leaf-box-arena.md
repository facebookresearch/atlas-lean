# The leaf-box arena for the Muller memory lower bound

Let $C$ be a finite nonempty color set and $\mathcal F\subseteq 2^C$ with $C\in\mathcal F$. In its Zielonka tree, keep all children of each accepting node (a node whose label belongs to $\mathcal F$) and one child of each nonleaf rejecting node. Among rooted subtrees obtained this way, choose one, $T$, with the maximum number of leaves. Write $m_{\mathcal F}$ for that maximum. Consider the nontrivial case $m_{\mathcal F}>1$.

The arena has a single choice vertex for Eve, the **hub**, and one box for each leaf of $T$. Each round starts at the hub:

1. Eve chooses a leaf $s$ and enters its box. Along the path to $s$, write $C_1,D_1,\ldots,C_n,D_n$ for the successive pairs of an accepting label and its rejecting child label. The path may end at $D_n$ or at an accepting child of $D_n$.
2. Adam chooses an index $j$ between $1$ and $n$.
3. Adam chooses a color in $C_j$ and then a color in $C_j\setminus D_j$. The play visits a vertex of each chosen color, in that order, and returns to the hub.

The hub and choice vertices are uncolored; the intermediate colored vertices have forced continuations. Eve wins if the colors visited infinitely often form a member of $\mathcal F$.

## Depends on

- [Arenas, strategies and memory structures](arenas-strategies-and-memory-structures.md)
- [Muller, Rabin and Streett objectives](muller-rabin-and-streett-objectives.md)
- [Zielonka tree of a Muller condition](zielonka-tree-of-a-muller-condition.md)

## Proof depends on

None.

## Sources

- S. Dziembowski, M. Jurdziński and I. Walukiewicz, [“How much memory is needed to win infinite games?”](https://crypto.ethz.ch/publications/files/DzJuWa97.pdf#page=7), *LICS* (1997), Definition 5 (a 1-subtree and its maximum leaf count), §4.1, proof of Theorem 14 and Figure 3(a)–(c) (the pick gadgets, leaf boxes and hub).
