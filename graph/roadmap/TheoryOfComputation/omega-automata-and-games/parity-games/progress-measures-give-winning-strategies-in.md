# Progress measures give winning strategies in parity games

Let $n,d\in\mathbb{N}$ and let $G$ be a parity game on positions $0,\ldots,n-1$, each owned by Even or Odd and each with at least one successor. Write $p(v)\in\{0,\ldots,d\}$ for the priority of $v$. Even wins a play exactly when the largest priority occurring infinitely often is even.

For each odd $i\le d$, let $n_i$ be the number of positions of priority $i$. A measure assigns each position either the value $\top$ or a tuple with coordinates $0\le m_i\le n_i$ indexed by these odd priorities. In the formalization the tuple is padded with zeros at even indices; if there are no odd indices, there is only one tuple besides $\top$.

A move from $v$ to $w$ progresses if $v$ has value $\top$, or if both values are tuples and the tuple at $w$ is no larger than the one at $v$, strictly smaller if $p(v)$ is odd. The comparison keeps only coordinates with indices at least $p(v)$ and compares them lexicographically from the largest index down. The measure is a *progress measure* if at every position owned by Even some move progresses, and at every position owned by Odd every move progresses.

Given a progress measure, Even has a positional strategy that chooses a progressing move at each position they own whose value is not $\top$. Every such strategy wins from every position whose value is not $\top$: every legal play from that position that follows the strategy at Even's positions is won by Even. At Even's positions of value $\top$, the strategy may choose any legal move. If there are no positions, the strategy is empty and there are no starting positions to check.

## Remarks

The source's claims beyond the statement above. These are Jurdziński's progress measures with the order of priorities reversed: replacing each priority $p$ by $D - p$ for an even $D \ge d$ turns the least-priority condition of the source into the largest-priority condition used here.

## Sources

- M. Jurdziński, "Small progress measures for solving parity games", *STACS 2000*, LNCS 1770, Springer, 2000, Corollary 7
