# Local connection (network creation) game

In the *local connection game* with edge price $\alpha \ge 0$ on a finite vertex set $V$, each vertex $u$ chooses a set
$s_u$ of other vertices to which it buys links. The formed graph $G(s)$ is the simple graph joining $u$ and $v$ if
$v \in s_u$ or $u \in s_v$; a link bought by both endpoints gives one edge. Vertex $u$ pays

$$
c_u(s) = \alpha\, |s_u| + \sum_{v \in V} d_{G(s)}(u, v) \in [0, \infty],
$$

where $d_{G(s)}(u, v)$ is the distance in $G(s)$, $0$ for $v = u$ and $+\infty$ when $v$ is unreachable from $u$. The
social cost of $s$ is the sum of all players' costs, so a link bought by both endpoints is paid twice. For a graph $H$
on $V$ the network cost is $\alpha\, |E(H)| + \sum_{u, v} d_H(u, v)$, which charges each edge once and sums the
distances over ordered pairs.

## Related topics

- [Social cost as purchases plus distances](../social-cost-eq.md): the price times the number of purchases plus the sum of ordered-pair distances, including for disconnected networks.

## Sources

- Eva Tardos and Tom Wexler, "Network Formation Games and the Potential Function Method", Algorithmic Game Theory, Cambridge University Press, 2007, §19.2.1, p. 490.
- Alex Fabrikant et al., "On a Network Creation Game", Proceedings of the Twenty-Second Annual Symposium on Principles of Distributed Computing, 2003.
