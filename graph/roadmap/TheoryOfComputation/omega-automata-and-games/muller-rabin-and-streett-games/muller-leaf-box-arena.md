# The leaf-box arena for the Muller memory lower bound

Let $C$ be a finite nonempty color set and $\mathcal F\subseteq 2^C$ with $C\in\mathcal F$. Use the Zielonka tree of Dziembowski, Jurdziński and Walukiewicz (Definition 2). Its root is labeled $C$. The children of a node labeled $S$ are **all** inclusion-maximal subsets of $S$ with the opposite acceptance status, where a label is accepting if it belongs to $\mathcal F$. In particular, $\varnothing$ is a child when it is maximal among those subsets.

Keep all children of each accepting node and one child of each nonleaf rejecting node. Choose a rooted subtree $T$ with the maximum number $m_{\mathcal F}$ of leaves among these choices. Consider the nontrivial case $m_{\mathcal F}>1$.

The arena has a single choice vertex for Eve, the **hub**, and one box for each leaf of $T$. Each round starts at the hub:

1. Eve chooses a leaf $s$ and enters its box. Along the path to $s$, write $C_1,D_1,\ldots,C_n,D_n$ for the successive pairs of an accepting label and its rejecting child label. The path ends either at $D_n$ or at an accepting child of $D_n$. If the terminal rejecting label is $D_n=\varnothing$, its pair $(C_n,D_n)$ is still one of Adam's choices.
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

- S. Dziembowski, M. Jurdziński and I. Walukiewicz, [“How much memory is needed to win infinite games?”](https://crypto.ethz.ch/publications/files/DzJuWa97.pdf#page=7), *LICS* (1997), Definitions 2 and 5 (the Zielonka tree, a 1-subtree and its maximum leaf count), §4.1, proof of Theorem 14 and Figure 3(a)–(c) (the pick gadgets, leaf boxes and hub).
