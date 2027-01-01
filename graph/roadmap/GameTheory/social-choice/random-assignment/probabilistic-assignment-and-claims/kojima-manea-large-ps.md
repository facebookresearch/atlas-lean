# Kojima-Manea large-market incentives of PS

In the probabilistic serial mechanism, an agent with given expected-utility preferences finds truthful reporting a dominant strategy once every object type has enough copies, regardless of how many other agents there are.

**Setting.** A finite set $O$ of object types with $|O|=K\ge 1$; type $a$ has $q_a\ge 1$ identical copies. Any finite number of agents report strict rankings of $O$. Probabilistic serial (PS): all agents eat at unit speed from their favorite type with remaining supply, each up to one unit in total, until every agent has eaten one unit or all supply is gone; $PS_{ia}$ is the amount of type $a$ agent $i$ eats. Agent $i$ has a utility $u_i:O\to\mathbb{R}$ with distinct values and evaluates outcomes by $\sum_au_i(a)PS_{ia}$.

**Theorem (Kojima and Manea 2010).** For every $K$ and every such $u_i$ there is $\bar q$, depending only on $K$ and $u_i$, such that if $q_a\ge\bar q$ for all $a\in O$, then for every number of other agents and every profile of their reports, reporting the ranking induced by $u_i$ maximizes agent $i$'s expected utility among all reports.

## Expansion

- Compare the eating schedule under truth with that under any misreport and bound how much a misreport can delay the exhaustion time of each type.
- With $q$ copies per type, one agent's report shifts exhaustion times by $O(1/q)$, so the gain from securing a less preferred type early is small.
- The loss from eating a worse type first is at least the minimum utility gap of $u_i$ times the length of time for which the worse type replaces a better one. This time can be short: with $q$ copies of each of two types and $N$ other agents, $N\gg q$, who all start with the better type, the loss is only $q/(N+1)$ times the gap. Compare gain and loss on this common scale; for $q$ beyond a threshold depending on $K$ and $u_i$, the loss dominates any gain.

## Depends on

None.

## Proof depends on

None.

## Sources

- Original paper: F. Kojima, M. Manea, Incentives in the probabilistic serial mechanism, Journal of Economic Theory 145 (2010), 106–123.
- Related later work on probabilistic serial in large markets: Y.-K. Che, F. Kojima, Asymptotic Equivalence of Probabilistic Serial and Random Priority Mechanisms, Econometrica 78 (2010), 1625–1672: [record](https://ideas.repec.org/a/ecm/emetrp/v78y2010i5p1625-1672.html).
