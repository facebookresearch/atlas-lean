# The Muller leaf arena needs a memory state for each leaf

Let $C$ be a finite set of colors and let $\mathcal F\subseteq 2^C$ contain a nonempty set. Consider any [leaf arena](../muller-leaf-arena.md) of $\mathcal F$, with start vertex $s$ and set $L$ of retained leaves. Every memory structure that Eve uses for a winning strategy from $s$ has at least $|L|=m_{\mathcal F}$ states, where $m_{\mathcal F}$ is the memory number of the [Zielonka tree](../zielonka-tree-of-a-muller-condition.md). This holds even when the updates of the memory depend on the full edge and not just on its color.

## Depends on

- [Leaf arena of a Muller condition](../muller-leaf-arena.md)
- [Zielonka tree of a Muller condition](../zielonka-tree-of-a-muller-condition.md)
- [Muller, Rabin and Streett objectives](../muller-rabin-and-streett-objectives.md)
- [Arenas, strategies and memory structures](../arenas-strategies-and-memory-structures.md)

## Proof depends on

- [Positional tests for individual leaves in a Muller game](../positional-tests-for-muller-leaves.md)
- [Forced moves at one vertex bound the memory from below](forced-moves-bound-the-memory-from-below.md)
- [The memory number counts the retained leaves of the Zielonka tree](memory-number-counts-the-retained-leaves.md), for $|L|=m_{\mathcal F}$

## Expansion

- Source check: compare the memory measure with Section 1.8 and Definition 3.2 of *Games on Graphs*, and the hypotheses for tightness with Theorem 3.9.

## Sources

- N. Fijalkow, *Introduction*, Section 1.8, and N. Fijalkow and F. Horn, *Regular games*, Definition 3.2 and Theorem 3.9, in N. Fijalkow (ed.), *Games on Graphs: From Logic and Automata to Algorithms*, Cambridge University Press, 2026 (numbering of arXiv:2305.10546v2), for memory structures, the memory number and the setting of the bound. The result for this arena is derived here.
