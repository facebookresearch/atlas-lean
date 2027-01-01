# Social cost in the local connection game

Let $V$ be a finite set, let $\alpha \ge 0$ be the price of a link, and let $s$ be a [purchase profile](purchase-profiles.md) on
$V$. The *social cost* of $s$ is the sum in $[0, \infty]$ of the [costs of all players](cost-of-a-player.md):

$$
\sum_{u \in V} \Bigl( \alpha\, |s_u| + \sum_{v \in V} d_{G(s)}(u, v) \Bigr),
$$

where $d_{G(s)}$ is the graph distance in the [network formed by $s$](network-formed-by-a-purchase-profile.md), $+\infty$ between
different components. A link bought by both endpoints is paid for twice, and every distance is counted for both ordered pairs.
[Social Cost eq](../social-cost-eq.md) writes the social cost as the price times the number of purchases plus the sum of the
distances.

## Sources

- Eva Tardos and Tom Wexler, "Network Formation Games and the Potential Function Method", Algorithmic Game Theory, Cambridge University Press, 2007, §19.2.1, p. 490.
