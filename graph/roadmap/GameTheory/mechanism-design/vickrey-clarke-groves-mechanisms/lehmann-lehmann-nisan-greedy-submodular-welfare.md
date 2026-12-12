# Lehmann–Lehmann–Nisan: greedy allocation for submodular bidders

For combinatorial auctions with normalized monotone submodular valuations, allocating the items one at a time, each to a bidder with the largest marginal value, achieves at least half of the optimal welfare, in any item order and with nm value queries.

**Theorem (Lehmann, Lehmann and Nisan, 2006).** Let $n \ge 1$ bidders have valuations $v_i : 2^X \to \mathbb R_{\ge 0}$ on a set $X$ of $m \ge 1$ items that are normalized ($v_i(\emptyset) = 0$), monotone and submodular (decreasing marginal utilities: $v_i(x \mid T) \le v_i(x \mid S)$ for $S \subseteq T$ and $x \notin T$, where $v(A \mid W) = v(A \cup W) - v(W)$). Start with $S_1 = \dots = S_n = \emptyset$ and process the items in any order; give each item $x$ to a bidder $j$ maximizing $v_j(x \mid S_j)$ (ties broken arbitrarily) and add $x$ to $S_j$. Then the resulting allocation satisfies

$$
\sum_i v_i(S_i) \ge \frac12 \max\Big\{\sum_i v_i(T_i) : T_1, \dots, T_n \text{ pairwise disjoint}\Big\}.
$$

The algorithm needs only value queries: since $v_j(S_j)$ is known from the previous step (initially $v_j(\emptyset) = 0$), each item requires one query $v_j(S_j \cup \{x\})$ per bidder, for $nm$ value queries in total.

## Expansion

The source proves the bound by induction on the number of items. Let item $1$ go to bidder $j$, with $p = v_j(\{1\})$, and let $Q'$ be the instance on the remaining items in which $v_j$ is replaced by $v_j(\cdot \mid \{1\})$; the marginal valuation of a normalized monotone submodular valuation is again one (Lemma 1 of the source), so the greedy run on the rest is the greedy run on $Q'$, and $\mathrm{ALG}(Q) = \mathrm{ALG}(Q') + p$. Removing item $1$ from an optimal allocation loses at most $p$ for the bidder $k$ that held it, since its marginal value for item $1$ is at most $v_k(\{1\}) \le v_j(\{1\}) = p$ by submodularity and the greedy choice, and at most $p$ for bidder $j$, by monotonicity; hence $\mathrm{OPT}(Q) \le \mathrm{OPT}(Q') + 2p \le 2\,\mathrm{ALG}(Q') + 2p = 2\,\mathrm{ALG}(Q)$.

An equivalent charging argument compares, for each item, the greedy marginal gain with the marginal value of the item to its owner in an optimal allocation. The source also notes that the welfare problem is maximization of a monotone submodular function over a partition matroid, so that a variant follows from the matroid greedy theorem of Fisher, Nemhauser and Wolsey.

Key unstated prerequisites needed before this node is ready for formalization:

- Normalized monotone set functions, marginal valuations and submodularity (decreasing marginal utilities).
- Closure of normalized monotone submodular valuations under taking marginal valuations.
- Value-query access and the accounting of $nm$ queries.
- Induction on the number of items comparing greedy and optimal welfare.

## Depends on

- [Normalized monotone valuations with diminishing marginal values are XOS](../combinatorial-auctions/is-xos-of-diminishing-marginal.md)
- [Value Query](../combinatorial-auctions/value-query.md)

## Proof depends on

- [Normalized monotone valuations with diminishing marginal values are XOS](../combinatorial-auctions/is-xos-of-diminishing-marginal.md)
- [Value Query](../combinatorial-auctions/value-query.md)

## Sources

- Benny Lehmann, Daniel Lehmann and Noam Nisan, "Combinatorial auctions with decreasing marginal utilities", *Games and Economic Behavior* 55(2), 2006, 270–296, [https://doi.org/10.1016/j.geb.2005.02.006](https://doi.org/10.1016/j.geb.2005.02.006) (greedy $2$-approximation for submodular valuations).
- Benny Lehmann, Daniel Lehmann and Noam Nisan, "Combinatorial Auctions with Decreasing Marginal Utilities", [arXiv:cs/0202015v2](https://arxiv.org/abs/cs/0202015v2) (Definitions 1, 3 and 5 in Section 2; Lemma 1; the greedy algorithm and Theorem 11 in Section 5.3; numbering of this version).
