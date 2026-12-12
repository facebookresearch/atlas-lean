# Edmonds–Pruhs: Ω(n log n) lower bound for proportional cake cutting in the Robertson–Webb model

Every deterministic protocol in the Robertson–Webb query model that gives each of $n$ players a piece worth at least $1/(cn)$ of the cake needs $\Omega(n(\log n - \log c))$ queries, even when pieces may be unions of intervals; with $(1+\varepsilon)$-approximate queries the bound extends to randomized protocols.

**Theorem (Edmonds and Pruhs, 2011).** The cake is $[0, 1]$ and each of $n \ge 2$ players $p$ has an additive, nonatomic value function $V_p(x_1, x_2) \in [0, 1]$ on subintervals with $V_p(0, 1) = 1$, continuous in its endpoints (so single points have value $0$ and every cut query below has an answer, by the intermediate value theorem). A *protocol* adaptively asks players queries: an *evaluation* $\mathrm{Eval}_p(x_1, x_2) = V_p(x_1, x_2)$, and a *cut* $\mathrm{Cut}_p(x_1, \alpha)$, for $0 \le \alpha \le V_p(x_1, 1)$, returning some $x_2 \ge x_1$ with $V_p(x_1, x_2) = \alpha$. Their $(1 + \varepsilon)$-approximate versions return a value within a factor $1 + \varepsilon$ of $V_p(x_1, x_2)$, respectively a point $x_2$ with $\alpha / (1 + \varepsilon) \le V_p(x_1, x_2) \le (1 + \varepsilon) \alpha$. At the end the protocol assigns to each player $p$ a piece $C_p$, a finite union of subintervals each of whose endpoints is an end of a cut made during the protocol, with the pieces pairwise disjoint; it is *$c$-fair*, for $c \ge 1$, if $V_p(C_p) \ge 1/(cn)$ for every $p$. The complexity of a protocol is the worst case, over value functions and over all answers that the query semantics allow (any valid point for a cut, any value within the allowed factor for an approximate query), of the number of queries, in expectation over the protocol's coins for a randomized protocol; a randomized protocol must output a $c$-fair allocation with probability $1$.

1. (Deterministic, exact queries.) Every deterministic $c$-fair protocol has complexity $\Omega(n (\log n - \log c))$; in particular it is $\Omega(n \log n)$ for exact proportionality ($c = 1$) and even for $c = n^{1 - \delta}$ with a fixed $\delta > 0$.
2. (Randomized, approximate queries.) For $0 \lt \varepsilon \le 1/2$, if the protocol may only use $(1 + \varepsilon)$-approximate queries, every randomized $c$-fair protocol has complexity $\Omega(n \log(n/c) / \log(1/\varepsilon))$, the denominator being at least $1$ in this range; for constant $\varepsilon$ this is $\Omega(n \log n)$ when $c = n^{1-\delta}$.

The Even–Paz divide-and-conquer protocol achieves exact proportionality with $O(n \log n)$ queries, so part 1 is tight for $c = 1$. Part 2 needs the bounded-precision queries: with exact queries a single player can find a piece that is thin and rich, as defined below, with $O(1)$ expected queries by a randomized protocol.

## Expansion

Both bounds reduce cake cutting to the single-player *thin-rich game*: find a piece of width at most $2/n$ and value at least $1/(cn)$. The players interact only through the protocol's queries, so if the thin-rich game needs $T(n)$ queries, a protocol making fewer than $\tfrac12 n T(n)$ queries leaves more than half of the players with a piece that is not both thin and rich; a non-rich piece violates $c$-fairness, and more than half of the players cannot all receive pieces of width more than $2/n$ while the pieces stay disjoint. For the deterministic bound, value functions are derived from *value trees*: balanced ternary trees whose $n/2$ leaves are the intervals of width $2/n$, in which every internal node gives value factor $1/2$ to one heavy child and $1/4$ to each of two light children. A rich leaf needs many heavy edges on its root path, and an adversary that reveals edge labels only as queries force it, making edges light where the protocol jumps ahead, shows that $\Omega(\log n - \log c)$ queries are needed. The randomized bound applies Yao's principle to value trees whose heavy edges are chosen independently at random, and bounds through a potential function the expected progress of each $(1 + \varepsilon)$-approximate query in a path-and-triangle game.

Key unstated prerequisites needed before this node is ready for formalization:

- The Robertson–Webb model with adaptive protocols, the allowed endpoints of allocated pieces, and exact and approximate evaluation and cut queries.
- The reduction from $c$-fair cake cutting to the thin-rich game.
- Value trees, the reduction to normal protocols that return a leaf, and the adversary argument for deterministic protocols.
- Yao's principle and the potential-function analysis of approximate queries for randomized protocols.

## Depends on

- [Cake cutting in the Robertson-Webb query model](../cake-cutting-in-the-robertson-webb-query-model.md)

## Proof depends on

- [Cake cutting in the Robertson-Webb query model](../cake-cutting-in-the-robertson-webb-query-model.md)
- [Even-Paz proportional protocol](../even-paz-proportional-protocol.md)

## Sources

- Jeff Edmonds and Kirk Pruhs, "Cake cutting really is not a piece of cake", ACM Transactions on Algorithms 7(4) (2011), Article 51, 1–12, [https://doi.org/10.1145/2000807.2000819](https://doi.org/10.1145/2000807.2000819) (main results; numbered locators on the next bullet).
- Jeff Edmonds and Kirk Pruhs, "Cake cutting really is not a piece of cake", Proceedings of the 17th Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2006), author copy, [http://www.cs.yorku.ca/~jeff/research/kirk/cake.lower/soda.pdf](http://www.cs.yorku.ca/~jeff/research/kirk/cake.lower/soda.pdf) (formal problem statement in Section 1.3; Theorem 1 and Lemmas 2–5 in Section 2 for part 1; Theorem 6 and Lemmas 7–10 in Section 3 for part 2; randomized thin-rich remark in Section 1.2).
