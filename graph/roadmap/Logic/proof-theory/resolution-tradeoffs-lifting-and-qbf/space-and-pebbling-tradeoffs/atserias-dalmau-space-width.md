# Atserias–Dalmau: resolution clause space is at least width

Atserias and Dalmau characterized resolution width by the existential pebble game and deduced that the clause space of a refutation is at least its width up to the initial clause width.

**Theorem (Atserias–Dalmau, 2008).** Let $F$ be an unsatisfiable CNF formula in which every clause has at most $k$ literals. Then the clause space needed to refute $F$ in resolution satisfies $\mathrm{CSpace}(F \vdash \bot) \ge \mathrm{W}(F \vdash \bot) - k + 1$, where $\mathrm{W}(F \vdash \bot)$ is the minimum width of a resolution refutation of $F$.

## Expansion

Width is characterized by a Spoiler–Duplicator game in which the Duplicator maintains a family of partial assignments of size at most $w$ that falsify no clause, is closed under restrictions and has the extension property; such a family exists exactly when no width-$w$ refutation exists. For space, a refutation in clause space $s$ yields a winning Spoiler strategy in the corresponding existential pebble game, with a number of pebbles bounded in terms of $s$ and $k$, by following the configurations of the refutation; comparing with the game characterization of width, with the pebble-count convention fixed as in the source, gives the inequality.

Key unstated prerequisites needed before this node is ready for formalization:

- Width of resolution refutations and the existential pebble game.
- Clause space of resolution refutations as configurations of memory.

## Depends on

- [Width of a clause](../../../propositional-logic/resolution-size-and-width/width.md)
- [Variable space and total space of resolution refutations](variable-and-total-space.md)

## Proof depends on

- [Width of a clause](../../../propositional-logic/resolution-size-and-width/width.md)
- [Variable space and total space of resolution refutations](variable-and-total-space.md)

## Sources

- A. Atserias and V. Dalmau, "A combinatorial characterization of resolution width", Journal of Computer and System Sciences 74(3) (2008), 323–334, [doi:10.1016/j.jcss.2007.06.025](https://doi.org/10.1016/j.jcss.2007.06.025) (main theorem, stated in the abstract and Section 1).
