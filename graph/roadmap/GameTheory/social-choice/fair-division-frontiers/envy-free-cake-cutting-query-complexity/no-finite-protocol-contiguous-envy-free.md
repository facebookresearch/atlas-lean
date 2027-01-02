# No finite protocol finds contiguous envy-free divisions for three or more agents

For $n \ge 3$ agents with nonatomic valuations on $[0, 1]$, there is no finite (bounded or unbounded but always terminating) protocol in the Robertson–Webb query model that always outputs an envy-free partition of $[0, 1]$ by $n - 1$ cuts with one of the resulting intervals for each agent, even though such partitions always exist by Stromquist's existence theorem for connected envy-free divisions. The impossibility holds already when every valuation has a strictly positive density, as in the rigid measure systems of the proof; for $n=3$ their densities lie between $\sqrt{2}/2$ and $\sqrt{2}$.

## Proof sketch

For three agents, construct rigid measure systems: families of valuations for which every envy-free division into intervals must cut at two specific points determined by hidden parameters. An adversary can choose the answers to the queries of any finite protocol so that, together with one agent's measure, they do not determine these parameters. So for any finite protocol there are valuations in the family consistent with all answers of such a query history for which the protocol's output cuts at the wrong points and is therefore not envy-free. For other valuations the queries may happen to test the right points. The construction extends to every $n \ge 3$.

## Depends on

- [Cake cutting in the Robertson-Webb query model](../../cake-cutting-in-the-robertson-webb-query-model.md)

## Sources

- W. Stromquist, "Envy-free cake divisions cannot be found by finite protocols", Electronic Journal of Combinatorics 15 (2008), R11.
