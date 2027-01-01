# Network cost in the local connection game

Let $V$ be a finite set, let $\alpha \ge 0$ be the price of a link, and let $H$ be a simple graph with vertex set $V$ and edge set
$E(H)$. The *network cost* of $H$ is

$$
\alpha\, |E(H)| + \sum_{(u, v) \in V \times V} d_H(u, v) \in [0, \infty],
$$

where $d_H$ is the graph distance in $H$, equal to $+\infty$ between different components. Each undirected edge is charged once, and
the distances are summed over ordered pairs, so every unordered pair of distinct vertices counts twice. The cost is infinite when
$H$ has two vertices in different components.

## Sources

- Eva Tardos and Tom Wexler, "Network Formation Games and the Potential Function Method", Algorithmic Game Theory, Cambridge University Press, 2007, §19.2.1, p. 490.
