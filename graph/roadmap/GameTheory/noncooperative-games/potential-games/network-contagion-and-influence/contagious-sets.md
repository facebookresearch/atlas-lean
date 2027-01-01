# Contagious sets under progressive updates

Let $G$ be a simple graph in which every vertex has finitely many neighbours, let $q$ be a real number and let $S$ be a set of vertices. Iterate the [progressive step](progressive-best-response-step.md) $\bar h_q$ from $S$: put $S_0 = S$ and $S_{n+1} = \bar h_q(S_n)$. The set $S$ is *contagious* for $q$ if every vertex eventually adopts permanently: for every vertex $v$ there is an $n$ with $v \in S_k$ for all $k \ge n$.

The number $n$ may depend on $v$, so an infinite graph need not be filled at any finite step. The set $S$ need not be finite.

## Sources

- Jon Kleinberg, "Cascading Behavior in Networks: Algorithmic and Economic Issues", Algorithmic Game Theory, Cambridge University Press, 2007, Chapter 24, pp. 613–632, §2.
- Stephen Morris, ["Contagion"](https://doi.org/10.1111/1467-937X.00121), Review of Economic Studies 67(1), 2000, pp. 57–78.
