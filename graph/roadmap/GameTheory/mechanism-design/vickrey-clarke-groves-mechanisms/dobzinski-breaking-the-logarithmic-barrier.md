# Dobzinski: breaking the logarithmic barrier for truthful combinatorial auctions

For combinatorial auctions with submodular, or more generally XOS, bidders accessed by value and demand queries, there is a universally truthful mechanism with polynomially many queries whose expected welfare is within a factor O(√log m) of the optimum; for budget-additive bidders it runs in polynomial time.

**Theorem (Dobzinski, 2016).** Let $M$ be a set of $m$ items and let each of $n$ bidders have a normalized, monotone XOS valuation $v_i$ ($v_i(S) = \max_r a_r(S)$ over finitely many additive clauses $a_r$; submodular valuations are XOS), accessed only through value queries and demand queries; no query returns a clause. A randomized mechanism is *universally truthful* if it is a probability distribution over deterministic dominant-strategy truthful mechanisms. Then there are absolute constants $C, m_0$ and a universally truthful mechanism using polynomially many (in $m$ and $n$) value and demand queries such that, for every $m \ge m_0$ and every profile,

$$
\mathbb E\Big[\sum_i v_i(A_i)\Big] \ge \frac{\mathrm{OPT}}{C \sqrt{\log m}},
$$

where $A$ is the random allocation and $\mathrm{OPT}$ the optimal welfare; the bound has no additional $\log\log m$ factor. If every bidder is *budget additive*, $v_i(S) = \min(b_i, \sum_{j \in S} v_i(\{j\}))$, and the valuations are given explicitly, the demand queries the mechanism asks (integer prices between $1$ and $\mathrm{poly}(m)$ after scaling) can be answered in polynomial time by dynamic programming, so the mechanism runs in polynomial time with the same guarantee.

## Expansion

With $\alpha = \sqrt{\log m}$, the mechanism sells the grand bundle by a second-price auction with probability $1/2$. Otherwise it assigns each bidder independently and uniformly to one of three groups STAT, UNIFORM and FINAL; runs a constant-factor approximation algorithm on STAT to obtain an allocation APX; groups the price levels (bins) $1, \dots, 4\log m$ of APX into $\alpha$ chunks; and, chunk by chunk in ascending order, runs a fixed-price auction for UNIFORM (in a uniformly random order) at a uniform price equal to half the chunk's smallest bin price, ending with that allocation with probability $1/\alpha$ and otherwise raising the prices of the items sold to half the price of a randomly chosen bin of the chunk. If no chunk ends the mechanism, a final fixed-price auction for FINAL at the accumulated prices determines the outcome. Bidders in STAT never receive items, and the prices offered to a bidder in UNIFORM or FINAL are fixed before it answers, which gives universal truthfulness; the welfare is earned by the grand-bundle auction, one of the UNIFORM auctions, or the FINAL auction.

The analysis shows that a chunk that is not easily approximated by its uniform-price auction sells items whose supporting prices are, in expectation, a constant fraction of its contribution, and balances the $\alpha$ chunks against the stopping probability $1/\alpha$. This bound was later improved to $O((\log\log m)^3)$ by Assadi and Singla with a different price-learning mechanism. As there, the restriction $m \ge m_0$ only keeps the logarithm positive: the grand-bundle branch alone earns at least $\mathrm{OPT}/(2m)$ in expectation, so a bound with $\max\{1, \sqrt{\log m}\}$ holds for all $m \ge 1$ after enlarging $C$.

Key unstated prerequisites needed before this node is ready for formalization:

- Normalized monotone XOS valuations, supporting prices, and value and demand query access.
- Universal truthfulness, and truthfulness of fixed-price auctions and the grand-bundle second-price auction.
- Bins and chunks of an allocation by supporting-price levels, and the fixed-price auction lemma for random bidder orders.
- The dynamic program answering demand queries of budget-additive valuations at polynomially bounded integer prices.

## Depends on

- [XOS valuations](../combinatorial-auctions/is-xos-2.md)
- [Universally truthful and truthful-in-expectation randomized mechanisms](../dsic-characterizations/universally-truthful-and-truthful-in-expectation-randomized-mechanisms.md)
- [Demand Query](../combinatorial-auctions/demand-query.md)
- [Value Query](../combinatorial-auctions/value-query.md)

## Proof depends on

- [XOS valuations](../combinatorial-auctions/is-xos-2.md)
- [Universally truthful and truthful-in-expectation randomized mechanisms](../dsic-characterizations/universally-truthful-and-truthful-in-expectation-randomized-mechanisms.md)
- [Demand Query](../combinatorial-auctions/demand-query.md)
- [Value Query](../combinatorial-auctions/value-query.md)
- [Normalized monotone valuations with diminishing marginal values are XOS](../combinatorial-auctions/is-xos-of-diminishing-marginal.md)

## Sources

- Shahar Dobzinski, "Breaking the logarithmic barrier for truthful combinatorial auctions with submodular bidders", *Proceedings of the 48th Annual ACM Symposium on Theory of Computing (STOC 2016)*, 2016, 940–948, [https://doi.org/10.1145/2897518.2897569](https://doi.org/10.1145/2897518.2897569) (main theorems).
- Shahar Dobzinski, "Breaking the Logarithmic Barrier for Truthful Combinatorial Auctions with Submodular Bidders", *SIAM Journal on Computing* 50(3), 2019, STOC16-1–STOC16-17, [https://doi.org/10.1137/16m1088594](https://doi.org/10.1137/16m1088594) (journal version).
- Shahar Dobzinski, "Breaking the Logarithmic Barrier for Truthful Combinatorial Auctions with Submodular Bidders", [arXiv:1602.05914v2](https://arxiv.org/abs/1602.05914v2) (mechanism in Section 3; Definition 2.1; Theorem 3.1; Proposition 6.1 and Corollary 6.2 in Section 6; numbering of this version).
