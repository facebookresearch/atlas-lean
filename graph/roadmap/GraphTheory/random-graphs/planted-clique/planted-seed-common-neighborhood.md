# Concentration of the common neighborhood of a planted seed

Let $n$ be a natural number and $S \subseteq \{0, \ldots, n-1\}$ with $|S| < n$. Let $G(n, 1/2, S)$ be the planted-clique random graph on the vertex set $\{0, \ldots, n-1\}$: each pair of distinct vertices is joined independently with probability $1/2$, and then every pair of distinct vertices of $S$ is joined; for a vertex set $U$ and $A \subseteq U$, $G(U, 1/2, A)$ is the same model on $U$ with planted set $A$. In $G(n, 1/2, S)$, let $T \subseteq S$ and let $N(T)$ be the common neighborhood of $T$ (vertices outside $T$ adjacent to all of $T$). Then almost surely $S \setminus T \subseteq N(T)$ and $|N(T)| = |S| - |T| + \sum_{v \notin S} Z_v$, where $Z_v$ is the indicator that $v \in N(T)$; these $n - |S|$ indicators are independent, each of mean $2^{-|T|}$. For every $\varepsilon \ge 0$,

$$
\Pr\Bigl[|N(T)| \ge |S| - |T| + \frac{n - |S|}{2^{|T|}} + \varepsilon\Bigr] \le \exp\Bigl(-\frac{2\varepsilon^2}{n - |S|}\Bigr),
$$

and $|N(T)| < |S| + 2n/2^{|T|}$ except with probability at most $\exp(-2n/4^{|T|})$. Moreover $N(T)$ is independent of the graph induced on the vertices outside $T$, and for every set $U$ of vertices outside $T$ with $\Pr[N(T) = U] > 0$, we have $S \setminus T \subseteq U$ and, conditionally on $N(T) = U$, the graph induced on $U$ is distributed as $G(U, 1/2, S \setminus T)$.

## Sources

- Noga Alon, Michael Krivelevich and Benny Sudakov, "Finding a large hidden clique in a random graph", Random Structures & Algorithms 13(3-4), 1998.
