# Small game parity progress measures witness the winning region

Let $G$ be a finite [parity game](parity-game.md) with priorities in $\{0, \dots, d - 1\}$, where player Even wins an infinite play when the largest priority occurring infinitely often is even. For each odd priority $i$ let $n_i$ be the number of positions of priority $i$, and let $M_G$ be the set of tuples $(m_i)_{i \text{ odd}}$ with $0 \le m_i \le n_i$, together with a top element $\top$. For a priority $p$, the truncation $x|_p$ of a tuple keeps the components with index at least $p$, and truncated tuples are compared lexicographically starting from the largest index; $\top$ is above every tuple, and its truncation $\top|_p = \top$ is above every truncated tuple. A *game parity progress measure* is a map $\rho$ from positions to $M_G$ such that every position of Even has some successor $w$, and every position of Odd has all successors $w$, along which $\rho$ *progresses* from $v$: $\rho(v)|_{p(v)} \ge \rho(w)|_{p(v)}$, strictly if $p(v)$ is odd, unless $\rho(v) = \top$.

**Theorem.** $G$ has a game parity progress measure $\rho$ such that the positions $v$ with $\rho(v) \ne \top$ are exactly Even's [winning region](winning-region.md).

The measure is *small* because its values lie in $M_G$, whose odd components are bounded by the numbers $n_i$ of positions of each odd priority. The proof takes a single positional strategy $\sigma$ of Even that wins from every position of her winning region $W$ and keeps its plays inside $W$. In the graph on $W$ that keeps only the moves of $\sigma$ at Even's positions, the largest priority on every cycle is even; such a graph has a *parity progress measure*, a map to the tuples of $M_G$ that progresses along every edge, built by induction on the number of positions, and giving the value $\top$ outside $W$ makes it a game parity progress measure.

These are Jurdziński's progress measures with the order of priorities reversed: replacing each priority $p$ by $D - p$ for an even $D \ge d - 1$ turns the least-priority condition of the source into the largest-priority condition used here.

## Depends on

- [Parity game](parity-game.md)
- [Winning region of a parity game](winning-region.md)

## Proof depends on

- [Uniform positional winning strategies on winning regions](uniform-positional-winning-strategies-on.md)
- [Reversing priorities exchanges the min-parity and max-parity conditions](../parity-condition-on-infinite-sequences/reversing-priorities-exchanges-min-parity-and.md)

## Sources

- M. Jurdziński, "Small progress measures for solving parity games", *STACS 2000*, LNCS 1770, Springer, 2000, Proposition 2, Theorem 5 (small parity progress measure), Definition 6 and Corollary 8 (small game parity progress measure)
