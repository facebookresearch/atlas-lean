# Feige: rounding the welfare LP for subadditive and fractionally subadditive utilities

Any fractional solution of the welfare-maximizing linear program can be rounded, without access to the utility functions, to an allocation of expected welfare at least (1 − ε)/2 of its value for subadditive utilities and at least 1 − 1/e of its value for fractionally subadditive (XOS) utilities.

**Theorem (Feige, 2009).** There are $m$ items and $n$ players with utility functions $w_i : 2^{[m]} \to \mathbb R$ that are nonnegative and monotone ($w_i(\emptyset) = 0$ is not assumed). The *welfare-maximizing LP* maximizes $\sum_{i,S} x_{i,S} w_i(S)$ subject to $\sum_{i,\, S \ni j} x_{i,S} \le 1$ for every item $j$, $\sum_S x_{i,S} \le 1$ for every player $i$, and $x \ge 0$. Let $x$ be any feasible solution with finitely many nonzero coordinates, given explicitly, and let $w(x) = \sum_{i,S} x_{i,S} w_i(S)$ be its value. The rounding procedures below are *oblivious*: they read only $x$, not the utility functions.

1. If every $w_i$ is fractionally subadditive (equivalently, a maximum of finitely many additive functions, i.e. XOS), a three-step randomized rounding outputs a feasible allocation of expected welfare at least $(1 - 1/e)\, w(x)$.
2. If every $w_i$ is subadditive ($w_i(S \cup S') \le w_i(S) + w_i(S')$), then for every $\varepsilon > 0$, which may depend on $x$, the guiding-graph rounding with a guiding graph of girth at least $g(\varepsilon)$ outputs a feasible allocation of expected welfare at least $(1 - \varepsilon)\, w(x)/2$. Consequently some feasible allocation has welfare at least $w(x)/2$, so the integrality gap of the LP is at most $2$ for subadditive utilities.

The relevant part of the guiding graph can be generated on demand, giving an expected-polynomial-time rounding; and for ratio $\frac12 - \varepsilon$ a version visiting $O(nm/\varepsilon^2)$ edges of the guiding graph suffices. The source states, citing Dobzinski, Nisan and Schapira, that the LP can be solved optimally in polynomial time with a demand oracle; with an optimal $x$ the items give polynomial-time randomized approximation algorithms with these expected ratios.

## Expansion

In the three-step rounding each player draws a tentative set from its distribution $x_{i,\cdot}$, and contested items are resolved among the players who drew them by a randomized rule; for an item $j$ in player $i$'s tentative set, player $i$ keeps $j$ with probability at least $1 - 1/e$, and fractional subadditivity converts this item-wise guarantee into the welfare bound (Proposition 2.3 of the source). The source also states the stronger factor $1 - (1 - 1/n)^n$ (Theorem 3.2) but omits its proof. For subadditive utilities, item-wise guarantees do not suffice; the guiding-graph rounding couples the players' choices through the edge labels of a high-girth regular graph so that each player's final set is, in expectation, at least half of a tentative set's value, and the proof combines three propositions on the tree-like neighbourhoods of the graph.

Welfare maximization with subadditive utilities is NP-hard (Proposition 1.2 of the source), so the approximation results concern the LP value. The rounding operates on the explicit solution $x$ and reads no utility values.

Key unstated prerequisites needed before this node is ready for formalization:

- The welfare-maximizing LP and its optimal solution with a demand oracle, as established by Dobzinski, Nisan and Schapira.
- Fractional subadditivity, its equivalence with the XOS form, and subadditivity of set functions.
- The three-step contention resolution and its $1 - 1/e$ per-item bound.
- High-girth regular guiding graphs, the guiding-graph rounding and its on-demand generation.

## Depends on

- [XOS valuations](../combinatorial-auctions/is-xos-2.md)
- [Combinatorial auction LP relaxation and Walrasian equilibrium](../combinatorial-auctions/combinatorial-auction-lp-relaxation-and-walrasian-equilibrium.md)

## Proof depends on

- [XOS valuations](../combinatorial-auctions/is-xos-2.md)
- [Combinatorial auction LP relaxation and Walrasian equilibrium](../combinatorial-auctions/combinatorial-auction-lp-relaxation-and-walrasian-equilibrium.md)
- [XOS valuations are subadditive](../combinatorial-auctions/subadditive.md)
- [Demand Query](../combinatorial-auctions/demand-query.md)

## Sources

- Uriel Feige, "On Maximizing Welfare When Utility Functions Are Subadditive", *SIAM Journal on Computing* 39(1), 2009, 122–142, [https://doi.org/10.1137/070680977](https://doi.org/10.1137/070680977) (main theorems).
- Uriel Feige, "On Maximizing Welfare when Utility Functions are Subadditive", author's version dated October 8, 2007, [https://www.wisdom.weizmann.ac.il/~feige/mypapers/subadditive.pdf](https://www.wisdom.weizmann.ac.il/~feige/mypapers/subadditive.pdf) (the LP in Section 1; Propositions 1.1–1.2; Theorems 3.2, 3.3 and 3.9 in Section 3 with the remarks after Theorem 3.9; numbering of this version).
