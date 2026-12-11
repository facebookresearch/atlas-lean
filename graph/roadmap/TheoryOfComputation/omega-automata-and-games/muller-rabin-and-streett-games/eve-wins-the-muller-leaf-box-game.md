# Eve wins the Muller leaf-box game

Let $C$ be a finite nonempty color set and $\mathcal F\subseteq 2^C$ contain $C$. Let $T$ be a Zielonka subtree with the maximum number $m_{\mathcal F}>1$ of leaves, retaining all children at accepting nodes and one at each nonleaf rejecting node. In the [leaf-box arena](muller-leaf-box-arena.md) built from $T$, Eve has a strategy from the hub that ensures the set of infinitely recurring colors belongs to $\mathcal F$.

## Proof idea

Fix a cyclic order on the children at each accepting node. Suppose Adam chose index $j$ in the preceding round, selecting the rejecting child $D_j$ of the accepting node labeled $C_j$ on the preceding leaf path. In the next round Eve chooses a leaf below the next child of that same node, wrapping around after the last child.

## Depends on

- [The leaf-box arena for the Muller memory lower bound](muller-leaf-box-arena.md)
- [Arenas, strategies and memory structures](arenas-strategies-and-memory-structures.md)
- [Muller, Rabin and Streett objectives](muller-rabin-and-streett-objectives.md)
- [Zielonka tree of a Muller condition](zielonka-tree-of-a-muller-condition.md)

## Proof depends on

None.

## Sources

- S. Dziembowski, M. Jurdziński and I. Walukiewicz, [“How much memory is needed to win infinite games?”](https://crypto.ethz.ch/publications/files/DzJuWa97.pdf#page=7), *LICS* (1997), §4.1, Claim 14.1 and its strategy in the proof of Theorem 14.
