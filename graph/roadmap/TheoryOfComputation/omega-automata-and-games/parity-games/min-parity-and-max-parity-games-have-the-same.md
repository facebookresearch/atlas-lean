# Min-parity and max-parity games have the same winners after reversing priorities

Let $G$ be a [parity game](parity-game.md) with natural-number priorities $p(v) \le d$ at every position $v$. Let $d,D \in \mathbb{N}$ with $D \ge d$ and $D$ even. Let $G'$ be the game on the same arena, with the same owners and moves, and with priorities $p'(v) = D - p(v)$. The subtraction does not truncate. No finiteness or nonemptiness assumption on the positions is needed.

**Theorem.**
1. A play is won by Even in $G$ under the min-parity condition (the least priority occurring infinitely often is even) if and only if it is won by Even in $G'$ under the max-parity condition (the largest priority occurring infinitely often is even).
2. For each player and each starting position, the same strategies win in both games, whether strategies may use the entire history or are restricted to [positional strategies](positional-strategy.md). Each player's winning region is therefore unchanged in each strategy class.

Odd wins when the corresponding recurring priority is odd. A strategy wins from a position if every play from there following its choices is won by its player. The winning region for a class of strategies consists of the starting positions admitting such a strategy in that class. If there are no positions, both regions are empty and there are no plays.

The corresponding result for priority sequences is the [sequence lemma](../parity-condition-on-infinite-sequences/reversing-priorities-exchanges-min-parity-and.md).

## Sources

- M. Jurdziński, "Small progress measures for solving parity games", *STACS 2000*, LNCS 1770, Springer, 2000, <https://www.dcs.warwick.ac.uk/people/academic/Marcin.Jurdzinski/Papers/Jur00-STACS.pdf>, Section 2 (min-parity convention) (not read; unverified).
- E. Grädel and I. Walukiewicz, "Positional determinacy of games with infinitely many priorities", *Logical Methods in Computer Science* 2(4:6), 2006, <https://arxiv.org/pdf/cs/0610035>, Introduction (parity games and the min-parity condition) (not read; unverified).
