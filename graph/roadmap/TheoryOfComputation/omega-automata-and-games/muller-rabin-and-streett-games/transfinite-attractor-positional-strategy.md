# A positional strategy reaches the target from its transfinite attractor

Let $W$ be the vertex set of a subarena in a two-player turn-based arena. Every vertex of $W$ has a successor in $W$, and only moves within $W$ are allowed. Fix a player $i$ and a target set $T$. The arena and its out-degrees may be infinite.

Construct the attractor in $W$ by ordinal stages. Start with $A_0=T\cap W$. At a successor stage, add to $A_\alpha$ every vertex of $i$ with some successor in $A_\alpha$ and every vertex of the opponent all of whose successors in $W$ belong to $A_\alpha$. At a nonzero limit ordinal take the union of the earlier stages. The union of the stages is the attractor of $T$ for $i$ in $W$.

There is one positional strategy for $i$ such that, from every vertex in this attractor, every play in the subarena consistent with the strategy visits $T$ after finitely many moves (possibly zero).

## Proof idea

Use the first stage containing a vertex as its rank. Before reaching the target, the attractor strategy chooses a successor of smaller rank at the player's vertices; at an opponent vertex every allowed successor has smaller rank. The ordinal ranks cannot decrease forever.

## Depends on

- [Arenas, strategies and memory structures](arenas-strategies-and-memory-structures.md)
- [Controllable predecessor](../parity-games/cpre.md)
- [Attractor](../parity-games/attractor.md)

## Proof depends on

- [Well-founded induction](../../../Order/ordered-sets/well-founded-induction.md)

## Sources

- S. Dziembowski, M. Jurdziński and I. Walukiewicz, [“How much memory is needed to win infinite games?”](https://crypto.ethz.ch/publications/files/DzJuWa97.pdf#page=4), *LICS* (1997), §3, Definition 3 (transfinite stages in a subarena) and the remark immediately following it (memoryless forcing).
- N. Fijalkow, “Introduction”, in N. Fijalkow (ed.), *Games on Graphs: From Logic and Automata to Algorithms*, Cambridge University Press (2026), [§1.2, Lemma 1.1 and Remark 1.3](https://arxiv.org/pdf/2305.10546v2#page=20) (the rank strategy and its extension to infinite arenas).
