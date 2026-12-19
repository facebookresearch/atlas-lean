# Sharpness of the Muller memory bound

Let $C$ be a finite nonempty set of colors, let $\mathcal F\subseteq 2^C$, and let $m_{\mathcal F}$ be the value of its Zielonka tree (one at leaves, sum at accepting nonleaves, maximum at rejecting nonleaves). Suppose that $\mathcal F$ contains at least one nonempty set. There is a finite two-player arena with a partial edge coloring by $C$ and a starting vertex from which Eve wins with $m_{\mathcal F}$ memory states, but has no winning strategy with fewer. A memory update may read the actual edge. Every infinite play traverses infinitely many colored edges; Eve wins exactly when the colors occurring infinitely often form a member of $\mathcal F$.

If $\mathcal F$ has no nonempty member, Eve wins no play.

## Proof idea

For the nontrivial bound, Dziembowski, Jurdziński and Walukiewicz use a subtree with $m_{\mathcal F}$ leaves. If the root rejects, they pass to an accepting child attaining the maximum. In their arena all choices of a leaf box are made at the same vertex. A strategy with fewer states than boxes must omit a box altogether, whereas Eve can win when all boxes are available. The source arena colors vertices partially; the same colors may be read on the outgoing edges of those vertices.

## Depends on

- [Arenas, strategies and memory structures](arenas-strategies-and-memory-structures.md)
- [Muller, Rabin and Streett objectives](muller-rabin-and-streett-objectives.md)
- [Zielonka tree of a Muller condition](zielonka-tree-of-a-muller-condition.md)

## Proof depends on

- [Eve wins the Muller leaf-box game](eve-wins-the-muller-leaf-box-game.md)
- [Omitting a leaf box loses the Muller game](omitting-a-muller-leaf-box-loses.md)
- [The Zielonka memory bound for Eve in Muller games](muller-memory-upper-bound.md)

## Sources

- S. Dziembowski, M. Jurdziński and I. Walukiewicz, [“How much memory is needed to win infinite games?”](https://crypto.ethz.ch/publications/files/DzJuWa97.pdf#page=7), *LICS* (1997), §4.1, Theorem 14, Figure 3 and Claims 14.1–14.2.
- N. Fijalkow (ed.), *Games on Graphs: From Logic and Automata to Algorithms*, Cambridge University Press (2026), [§1.3 (partial colorings) and Chapter 3 by N. Fijalkow and F. Horn, §§3.1–3.2, Definition 3.2 and Theorem 3.9](https://arxiv.org/pdf/2305.10546v2#page=121).
