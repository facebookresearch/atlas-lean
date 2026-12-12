# Chen–Lai–Parkes–Procaccia: truthful and fair cake cutting

For piecewise uniform valuations there is a deterministic polynomial-time cake-cutting mechanism, with free disposal, that is truthful, proportional, envy-free and Pareto-efficient; for piecewise linear valuations a randomized mechanism using perfect partitions is truthful in expectation and always proportional and envy-free.

**Theorem (Chen, Lai, Parkes and Procaccia, 2013).** The cake is $[0, 1]$, a *piece* is a finite union of subintervals, and $\mathrm{len}$ denotes total length. Each of $n \ge 1$ agents has a piecewise continuous density $v_i : [0, 1] \to [0, \infty)$ with $\int_0^1 v_i = 1$ and valuation $V_i(X) = \int_X v_i$, which is additive and non-atomic, so endpoints of intervals do not matter. A *mechanism* maps reported valuations from a class $\mathcal V$ to an allocation $(A_1, \dots, A_n)$ of pairwise disjoint pieces; the rest of the cake may be discarded (free disposal). An allocation is *proportional* if $V_i(A_i) \ge 1/n$ for all $i$, *envy-free* if $V_i(A_i) \ge V_i(A_j)$ for all $i, j$, and *Pareto-efficient* if no allocation gives every agent weakly more and some agent strictly more. A deterministic mechanism is *truthful* on $\mathcal V$ if for every agent $i$, all $V_1, \dots, V_n \in \mathcal V$ and every misreport $V'_i \in \mathcal V$, $V_i(f_i(V)) \ge V_i(f_i(V'_i, V_{-i}))$; a randomized mechanism is *truthful in expectation* if this holds for expected values over its randomness, and *universally* proportional or envy-free if every allocation it can output is.

1. (Deterministic mechanism.) A valuation is *piecewise uniform* if $v_i = \mathbf 1_{U_i} / \mathrm{len}(U_i)$ for a piece $U_i$ with $\mathrm{len}(U_i) > 0$, its *reference piece*; the input is the list of interval endpoints of the $U_i$, encoded in binary. For $S \subseteq N$ and a piece $X$ let $D(S, X) = X \cap \bigcup_{i \in S} U_i$ and $\mathrm{avg}(S, X) = \mathrm{len}(D(S, X)) / |S|$. Mechanism 1 starts from $S = N$, $X = [0, 1]$, and while $S \ne \emptyset$ picks $S_{\min} \in \arg\min_{\emptyset \ne S' \subseteq S} \mathrm{avg}(S', X)$, gives every agent of $S_{\min}$ a piece of length $\mathrm{avg}(S_{\min}, X)$ inside its own reference piece so that together they receive all of $D(S_{\min}, X)$ (an *exact allocation*, which exists for a minimizing set), and continues with $S \setminus S_{\min}$ and $X \setminus D(S_{\min}, X)$. On piecewise uniform valuations, with ties in both choices broken arbitrarily, Mechanism 1 is truthful, proportional, envy-free and Pareto-efficient, and runs in polynomial time.
2. (Randomized mechanism.) A *partition mechanism* computes from the reports a partition $\{X_1, \dots, X_n\}$ of $[0, 1]$, then draws a uniformly random permutation $\pi$ of the agents, independent of the reports, and gives agent $i$ the piece $X_{\pi(i)}$. Every partition mechanism is truthful in expectation, because an agent with true valuation $V_i$ receives expected value $\frac1n \sum_j V_i(X_j) = 1/n$ whatever it reports. If the partition is *perfect* for the reports, that is $V_i(X_j) = 1/n$ for all $i, j$, the mechanism is moreover universally proportional and envy-free with respect to the reported valuations. For piecewise linear valuations (and hence piecewise constant ones) a perfect partition is constructed explicitly: cut $[0, 1]$ at all breakpoints of all densities; on each resulting subinterval cut $2n$ pieces of equal length labelled $1, \dots, 2n$ from left to right, and put pieces $l$ and $2n - l + 1$ into $X_l$.

## Expansion

For part 1 the source reduces exact allocations to network flows: an exact allocation of $D(S, X)$ to $S$ exists if and only if a flow network from agents to desired intervals carries a flow of value $\mathrm{len}(D(S, X))$, which by max-flow/min-cut holds if and only if $\mathrm{len}(D(S', X)) \ge |S'| \, \mathrm{avg}(S, X)$ for all $S' \subseteq S$, and in particular for a set of minimum average. The amounts agents receive weakly increase along the sequence of chosen sets, which gives envy-freeness and proportionality, every desired interval is allocated to an agent desiring it, which gives Pareto-efficiency, and truthfulness is proved by showing that a misreport can only change which sets are chosen in ways that do not increase the length of truly desired cake the agent receives. For part 2, on each subinterval every density is linear, so the two pieces $l$ and $2n - l + 1$ placed symmetrically about the midpoint have the same total value for every agent, and each $X_l$ is worth exactly $1/n$ to every agent.

Key unstated prerequisites needed before this node is ready for formalization:

- Pieces of cake as finite unions of intervals, non-atomic additive valuations, and the classes of piecewise uniform, constant and linear densities with their finite encodings.
- The flow characterization of exact allocations and its use to compute a minimizing set and an exact allocation in polynomial time.
- The truthfulness argument for Mechanism 1 under free disposal.
- Randomized mechanisms, truthfulness in expectation, and universal fairness.

## Depends on

- [Cake cutting in the Robertson-Webb query model](../cake-cutting-in-the-robertson-webb-query-model.md)

## Proof depends on

- [Cake cutting in the Robertson-Webb query model](../cake-cutting-in-the-robertson-webb-query-model.md)

## Sources

- Yiling Chen, John K. Lai, David C. Parkes and Ariel D. Procaccia, "Truth, justice, and cake cutting", Games and Economic Behavior 77(1) (2013), 284–297, [https://doi.org/10.1016/j.geb.2012.10.009](https://doi.org/10.1016/j.geb.2012.10.009) (model in Section 2; Mechanism 1 and Theorem 3.1 in Section 3, with Lemmas 3.2 and 3.3 for the flow characterization; partition mechanisms and perfect partitions in Section 4).
