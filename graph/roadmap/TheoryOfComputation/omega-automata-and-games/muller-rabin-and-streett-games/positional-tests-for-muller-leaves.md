# Positional tests for individual leaves in a Muller game

Let $C$ be finite and let $\mathcal F \subseteq 2^C$ contain a nonempty set. Consider any [leaf arena](muller-leaf-arena.md) of $\mathcal F$, with start vertex $s$ and retained leaf set $L$.

For each $t \in L$, Adam has a positional strategy $\tau_t$ with the following property. On every infinite play from $s$ consistent with $\tau_t$, if Eve wins then she takes the edge from $s$ to $a_t$ infinitely often.

## Depends on

- [Leaf arena of a Muller condition](muller-leaf-arena.md)
- [Arenas, strategies and memory structures](arenas-strategies-and-memory-structures.md)
- [Muller, Rabin and Streett objectives](muller-rabin-and-streett-objectives.md)

## Proof depends on

- [Zielonka tree of a Muller condition](zielonka-tree-of-a-muller-condition.md)

## Expansion

- Source check: compare positional play with Section 1.8 and the node labels with Definition 3.1 of *Games on Graphs*.

## Sources

- N. Fijalkow, “Introduction”, Section 1.8, and N. Fijalkow and F. Horn, “Regular games”, Definition 3.1, in N. Fijalkow (ed.), *Games on Graphs: From Logic and Automata to Algorithms*, Cambridge University Press, 2026 (numbering of arXiv:2305.10546v2), for strategies and the Zielonka tree. The positional test is derived here.
