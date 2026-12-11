# The Zielonka memory bound for Eve in Muller games

Let $C$ be a finite nonempty set of colors and $\mathcal F\subseteq 2^C$. In a two-player turn-based game, Eve wins a play if the set of colors occurring infinitely often belongs to $\mathcal F$; Adam wins otherwise. Edges may be uncolored, provided every infinite play traverses infinitely many colored edges.

Let $m_{\mathcal F}$ be the value of the root of the Zielonka tree: a leaf has value one, a nonleaf whose label belongs to $\mathcal F$ has the sum of its children's values, and any other nonleaf has their maximum. From every vertex, either Eve has a winning strategy using at most $m_{\mathcal F}$ memory states, or Adam has a winning strategy. The arena need not be finite. Eve's memory update may depend on the edge taken, not just its color.

## Proof idea

In the finite-arena proof, Eve cycles through the child strategies at an accepting root and uses disjoint copies of their memories. In the dual case the strategy can reuse the same memory states in different regions. These are the sum and the maximum, respectively. The game-tree construction gives the bound on Eve's winning region also for infinite arenas.

## Depends on

- [Arenas, strategies and memory structures](arenas-strategies-and-memory-structures.md)
- [Muller, Rabin and Streett objectives](muller-rabin-and-streett-objectives.md)
- [Zielonka tree of a Muller condition](zielonka-tree-of-a-muller-condition.md)

## Proof depends on

- [Büchi–Landweber theorem](buchi-landweber-theorem.md)
- [Strategy construction on a Zielonka game tree](zielonka-game-tree-strategy-construction.md)

## Sources

- N. Fijalkow and F. Horn, “Regular games”, in N. Fijalkow (ed.), *Games on Graphs: From Logic and Automata to Algorithms*, Cambridge University Press (2026), [Chapter 3, Remark 3.1, Definition 3.2 and Theorem 3.9; proofs of Lemmas 3.4 and 3.5](https://arxiv.org/pdf/2305.10546v2#page=121). See also §§1.3 and 1.8 for partial colorings and one-sided determinacy.
- S. Dziembowski, M. Jurdziński and I. Walukiewicz, [“How much memory is needed to win infinite games?”](https://crypto.ethz.ch/publications/files/DzJuWa97.pdf), *LICS* (1997), §§2–3, Theorem 6 (the winning-region strategy).
