# Cost of a player in the local connection game

Let $V$ be a finite set, let $\alpha \ge 0$ be a real number, the price of a link, and let $s = (s_u)_{u \in V}$ be a
[purchase profile](purchase-profiles.md) on $V$. The cost of player $u$ is

$$
\alpha\, |s_u| + \sum_{v \in V} d_{G(s)}(u, v) \in [0, \infty],
$$

where $d_{G(s)}(u, v)$ is the graph distance in the [network formed by $s$](network-formed-by-a-purchase-profile.md), equal to
$+\infty$ when $u$ and $v$ lie in different components. The cost of $u$ is therefore infinite when some vertex cannot be reached
from $u$. The term $v = u$ contributes $0$.

## Sources

- Eva Tardos and Tom Wexler, "Network Formation Games and the Potential Function Method", Algorithmic Game Theory, Cambridge University Press, 2007, §19.2.1, p. 490.
