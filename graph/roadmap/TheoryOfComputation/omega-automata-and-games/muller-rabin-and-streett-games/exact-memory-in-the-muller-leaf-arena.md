# Exact memory in the Muller leaf arena

Let $C$ be a finite set of colors and let $\mathcal F \subseteq 2^C$ contain a nonempty set. In every [leaf arena](muller-leaf-arena.md) of $\mathcal F$, the set $L$ of retained leaves has cardinality $m_{\mathcal F}$, the memory number of the [Zielonka tree](zielonka-tree-of-a-muller-condition.md).

Eve has a winning strategy from the start vertex $s$ with memory set $L$ that plays the edge to $a_\ell$ in state $\ell$. Every memory structure implementing a winning strategy for Eve from $s$ has at least $m_{\mathcal F}$ states, even with updates that depend on the full edge rather than just its color.

## Depends on

- [Leaf arena of a Muller condition](muller-leaf-arena.md)
- [Zielonka tree of a Muller condition](zielonka-tree-of-a-muller-condition.md)
- [Muller, Rabin and Streett objectives](muller-rabin-and-streett-objectives.md)
- [Arenas, strategies and memory structures](arenas-strategies-and-memory-structures.md)

## Proof depends on

- [Positional tests for individual leaves in a Muller game](positional-tests-for-muller-leaves.md)

## Expansion

- Source check: compare the memory measure with Section 1.8 and Definition 3.2 of *Games on Graphs*, and the hypotheses for tightness with Theorem 3.9.

## Sources

- N. Fijalkow, “Introduction”, Section 1.8, and N. Fijalkow and F. Horn, “Regular games”, Definition 3.2 and Theorem 3.9, in N. Fijalkow (ed.), *Games on Graphs: From Logic and Automata to Algorithms*, Cambridge University Press, 2026 (numbering of arXiv:2305.10546v2), for memory structures, the memory number and the setting of the bound. The result for this arena is derived here.
