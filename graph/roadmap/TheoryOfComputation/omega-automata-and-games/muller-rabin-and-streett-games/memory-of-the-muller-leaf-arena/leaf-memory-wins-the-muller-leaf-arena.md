# One memory state for each leaf wins the Muller leaf arena

Let $C$ be a finite set of colors and let $\mathcal F\subseteq 2^C$ contain a nonempty set. Consider any [leaf arena](../muller-leaf-arena.md) of $\mathcal F$, with start vertex $s$ and set $L$ of retained leaves; for $\ell\in L$ the arena has an edge from $s$ to the vertex $a_\ell$ of Adam.

Eve has a winning strategy from $s$ that uses a memory structure whose set of states is $L$ and that plays the edge from $s$ to $a_\ell$ in the state $\ell$. Any leaf in $L$ can be the initial state.

## Depends on

- [Leaf arena of a Muller condition](../muller-leaf-arena.md)
- [Zielonka tree of a Muller condition](../zielonka-tree-of-a-muller-condition.md)
- [Muller, Rabin and Streett objectives](../muller-rabin-and-streett-objectives.md)
- [Arenas, strategies and memory structures](../arenas-strategies-and-memory-structures.md)

## Proof depends on

None.

## Expansion

- Source check: compare the strategy, which moves to the next child of the node that Adam chooses, with the proof of the upper bound in Theorem 3.9 of *Games on Graphs*.

## Sources

- N. Fijalkow, *Introduction*, Section 1.8, and N. Fijalkow and F. Horn, *Regular games*, Definition 3.2 and Theorem 3.9, in N. Fijalkow (ed.), *Games on Graphs: From Logic and Automata to Algorithms*, Cambridge University Press, 2026 (numbering of arXiv:2305.10546v2), for memory structures, the memory number and the setting of the bound. The result for this arena is derived here.
