# The network formed by a purchase profile

Let $s = (s_u)_{u \in V}$ be a [purchase profile](purchase-profiles.md) on a set $V$. The network $G(s)$ formed by $s$ is the simple
graph with vertex set $V$ in which distinct vertices $u$ and $v$ are adjacent if and only if at least one of them buys the link
between them:

$$
v \in s_u \quad \text{or} \quad u \in s_v .
$$

A link bought by both endpoints is still a single undirected edge.

## Sources

- Eva Tardos and Tom Wexler, "Network Formation Games and the Potential Function Method", Algorithmic Game Theory, Cambridge University Press, 2007, §19.2.1, p. 490.
