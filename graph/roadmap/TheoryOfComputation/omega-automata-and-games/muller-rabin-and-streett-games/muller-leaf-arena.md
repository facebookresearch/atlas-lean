# Leaf arena of a Muller condition

Let $C$ be a finite set of colors and let $\mathcal F \subseteq 2^C$ contain a nonempty set.
In the [Zielonka tree](zielonka-tree-of-a-muller-condition.md) of $\mathcal F$, write $S(u)$ for the label of a node $u$ and $m(u)$ for the memory number of its subtree. Call $u$ accepting if $S(u) \in \mathcal F$ and rejecting otherwise.

The retained tree contains the root. Each accepting node in it retains all its children. Each rejecting node with children retains just one child $v$ maximizing $m(v)$, with ties resolved arbitrarily. Write $L$ for the leaves of this tree, distinguishing nodes even when their labels coincide.

The *leaf arena* starts at Eve's vertex $s$. For each $\ell \in L$ there is an uncolored edge from $s$ to a separate vertex $a_\ell$ of Adam. At $a_\ell$ Adam chooses a pair $(u,B)$:

- $u$ is an accepting node on the path from the root to $\ell$, including $\ell$ if it is accepting.
- $B$ is either $S(u)$ or the label of a child of $u$ off that path.

Each choice has its own return path from $a_\ell$ to $s$. Its edges carry the colors in $B$ once each, in a fixed order on $C$. Distinct choices have distinct first edges, even for paths of length one. The internal vertices are private to the path, belong to Adam and have only the indicated outgoing edge. There are no other vertices or edges.

Eve wins exactly when the sequence of edge colors, omitting uncolored edges, satisfies $\mathrm{Muller}(\mathcal F)$.

## Depends on

- [Arenas, strategies and memory structures](arenas-strategies-and-memory-structures.md)
- [Muller, Rabin and Streett objectives](muller-rabin-and-streett-objectives.md)
- [Zielonka tree of a Muller condition](zielonka-tree-of-a-muller-condition.md)

## Expansion

- Source check: compare the tree and memory conventions with Definitions 3.1 and 3.2 of *Games on Graphs*, and the edge coloring convention with Theorem 3.9.

## Sources

- N. Fijalkow and F. Horn, “Regular games”, in N. Fijalkow (ed.), *Games on Graphs: From Logic and Automata to Algorithms*, Cambridge University Press, 2026, Chapter 3, Definitions 3.1 and 3.2 and Theorem 3.9 (numbering of arXiv:2305.10546v2), for the Zielonka tree, memory number and setting of the bound. The leaf arena is defined here.
