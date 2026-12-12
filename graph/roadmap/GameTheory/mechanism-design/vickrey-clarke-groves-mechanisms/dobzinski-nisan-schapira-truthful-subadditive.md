# Dobzinski–Nisan–Schapira: universally truthful mechanisms that succeed with high probability

For combinatorial auctions there are randomized polynomial-time mechanisms, universally truthful, that for every constant ε > 0 achieve with probability 1 − ε a welfare fraction Ω(ε³/√m) for general valuations with demand queries and Ω(ε³/log² m) for XOS valuations with demand and XOS queries.

**Theorem (Dobzinski, Nisan and Schapira, 2006).** Let $M$ be a set of $m$ items and let $n$ bidders have normalized monotone valuations $v_i : 2^M \to \mathbb R_{\ge 0}$. A randomized mechanism is *universally truthful* if every realization of its coins gives a deterministic dominant-strategy truthful mechanism. Write $\mathrm{OPT}$ for the optimal welfare and $A$ for the allocation produced.

1. (general valuations, demand queries) For every constant $\varepsilon > 0$ there is a universally truthful mechanism, running in polynomial time with access to demand queries, and a constant $C_\varepsilon = O(1/\varepsilon^3)$ such that with probability at least $1 - \varepsilon$, $\sum_i v_i(A_i) \ge \mathrm{OPT}/(C_\varepsilon \sqrt m)$; that is, it is an $O(\sqrt m/\varepsilon^3)$-approximation with probability $1 - \varepsilon$.
2. (XOS valuations, demand and XOS queries) For every constant $0 < \varepsilon < 1/2$ there is a universally truthful randomized polynomial-time mechanism that, for XOS valuations accessed by demand queries and XOS queries (a query returning a maximizing clause of a given bundle), is an $O(\log^2 m/\varepsilon^3)$-approximation with probability $1 - \varepsilon$, for $m \ge 2$; for valuations known to be submodular an XOS oracle can be simulated with a demand oracle, so demand queries alone suffice.

Both statements assume that the number of bidders $n$ is not constant; for constant $n$, selling all items as a bundle in a second-price auction is a truthful $\frac1n$-approximation. The guarantees are welfare fractions holding with probability $1 - \varepsilon$, not only in expectation; the source stresses that repetition cannot amplify them, because repetition can destroy truthfulness.

## Expansion

The mechanisms instantiate one framework. Each bidder is assigned independently to a group SEC-PRICE (probability $1 - \varepsilon$), FIXED (probability $\varepsilon/2$) or STAT (probability $\varepsilon/2$). STAT is used only to gather statistics: in item 1, the value $\mathrm{OPT}^*_{\mathrm{STAT}}$ of the optimal fractional solution of the linear-programming relaxation for the bidders of STAT, computable in polynomial time with demand queries. The bundle $M$ is then sold to SEC-PRICE in a second-price auction with reserve price $\mathrm{OPT}^*_{\mathrm{STAT}}/\sqrt m$; if there is no winner, the bidders of FIXED, in an order fixed independently of the reports, buy demanded bundles from the remaining items at the uniform price $p = \varepsilon \mathrm{OPT}^*_{\mathrm{STAT}}/(8m)$ per item. In item 2 the price is chosen from a supported allocation (Definition 5.1, Lemma 5.2: every allocation contains one with a single supporting price that keeps an $\Omega(1/\log m)$ fraction of its welfare).

Universal truthfulness: STAT bidders receive nothing, so their answers cannot help them; every other bidder can obtain items only in the second-price auction with a reserve that it does not influence, or in a fixed-price auction at prices it does not influence, choosing its own demanded bundle; ties in the auction and in demand answers can be broken by any fixed rule without affecting this. The approximation analysis splits into the case where one bidder values $M$ at a large fraction of the optimum, handled by the second-price auction since that bidder lands in SEC-PRICE with probability $1 - \varepsilon$, and the case where no bidder does, in which the random group FIXED holds a constant fraction of the fractional optimum with high probability and the statistics from STAT set a good price.

Key unstated prerequisites needed before this node is ready for formalization:

- Normalized monotone valuations, demand queries and XOS queries, and the linear-programming relaxation of welfare maximization with its demand-oracle solution.
- Universal truthfulness of the sampling framework: second-price auctions with a reserve price and fixed-price auctions.
- Concentration bounds for random bidder groups holding a constant fraction of the fractional optimum.
- Supported allocations of XOS valuations and the logarithmic loss of a single supporting price.

## Depends on

- [Universally truthful and truthful-in-expectation randomized mechanisms](../dsic-characterizations/universally-truthful-and-truthful-in-expectation-randomized-mechanisms.md)
- [Demand Query](../combinatorial-auctions/demand-query.md)
- [XOS valuations](../combinatorial-auctions/is-xos-2.md)

## Proof depends on

- [Universally truthful and truthful-in-expectation randomized mechanisms](../dsic-characterizations/universally-truthful-and-truthful-in-expectation-randomized-mechanisms.md)
- [Demand Query](../combinatorial-auctions/demand-query.md)
- [XOS valuations](../combinatorial-auctions/is-xos-2.md)
- [Combinatorial auction LP relaxation and Walrasian equilibrium](../combinatorial-auctions/combinatorial-auction-lp-relaxation-and-walrasian-equilibrium.md)
- [Deterministic `n`-approximation](../combinatorial-auctions/welfare-le-card-mul-grand-bundle-welfare.md)

## Sources

- Shahar Dobzinski, Noam Nisan and Michael Schapira, "Truthful randomized mechanisms for combinatorial auctions", *Journal of Computer and System Sciences* 78(1), 2012, 15–25, [https://doi.org/10.1016/j.jcss.2011.02.010](https://doi.org/10.1016/j.jcss.2011.02.010) (main theorems).
- Shahar Dobzinski, Noam Nisan and Michael Schapira, "Truthful randomized mechanisms for combinatorial auctions", *Proceedings of the 38th Annual ACM Symposium on Theory of Computing (STOC 2006)*, 2006, 644–652, [https://doi.org/10.1145/1132516.1132607](https://doi.org/10.1145/1132516.1132607) (conference version).
- Shahar Dobzinski, Noam Nisan and Michael Schapira, "Truthful Randomized Mechanisms for Combinatorial Auctions", authors' version distributed on Michael Schapira's publication page, [https://www.michaelschapira.com/_files/ugd/3b1e1e_b59df8654f3742788f91040ebae2218c.pdf](https://www.michaelschapira.com/_files/ugd/3b1e1e_b59df8654f3742788f91040ebae2218c.pdf) (the theorems in Section 1.3; the framework in Section 3; the algorithm and Theorem 4.1 in Section 4 with footnote 6; Definition 5.1, Lemma 5.2 and Theorem 5.3 in Section 5; numbering of this version).
