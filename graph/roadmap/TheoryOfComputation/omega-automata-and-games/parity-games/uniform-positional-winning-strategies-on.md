# Uniform positional winning strategies on winning regions

Let $G$ be a [parity game](parity-game.md) on a finite set of positions with the max-parity condition, in which every position has a move.

**Theorem.** The positions split into the winning regions $W_{\mathrm{Even}}$ and $W_{\mathrm{Odd}}$: every position lies in exactly one of them. Each [player](player.md) has a single positional strategy that [wins from](wins-from.md) every position of that player's winning region: every play starting there and conforming to the strategy is won by that player. Every positional strategy of a player keeps the plays it wins inside that player's winning region: if it wins from a position $v$, then every position of every play starting at $v$ and conforming to it lies in the winning region.

## Related topics

- [Finite parity games are positionally determined](finite-parity-games-are-positionally-determined.md): from each position one of the players wins with a positional strategy, which may depend on the starting position.

## Sources

- M. Jurdziński, "Small progress measures for solving parity games", *STACS 2000*, LNCS 1770, Springer, 2000, <https://www.dcs.warwick.ac.uk/people/academic/Marcin.Jurdzinski/Papers/Jur00-STACS.pdf>, Section 2: Theorem 1 (memoryless determinacy: a unique partition into winning sets with a winning strategy for each player from its set) and the characterization of winning strategies closed on a set.
- E. Grädel and I. Walukiewicz, "Positional determinacy of games with infinitely many priorities", *Logical Methods in Computer Science* 2(4:6), 2006, <https://arxiv.org/pdf/cs/0610035>, Introduction, item (3): parity games are positionally determined.
- W. Zielonka, "Infinite games on finitely coloured graphs with applications to automata on infinite trees", *Theoretical Computer Science* 200 (1998), 135–183, Section 3, Theorem 6 (p. 147), stated there for arenas in which moves alternate between the two players and colourings may be partial.
