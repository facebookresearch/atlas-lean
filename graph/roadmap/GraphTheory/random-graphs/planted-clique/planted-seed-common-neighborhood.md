# Concentration of the common neighborhood of a planted seed

In $G(n, 1/2, S)$ with $|S| < n$, let $T \subseteq S$ and let $N(T)$ be the common neighborhood of $T$ (vertices outside $T$ adjacent to all of $T$). Then almost surely $S \setminus T \subseteq N(T)$ and $|N(T)| = |S| - |T| + \sum_{v \notin S} Z_v$, where $Z_v$ is the indicator that $v \in N(T)$; these $n - |S|$ indicators are independent, each of mean $2^{-|T|}$. For every $\varepsilon \ge 0$,

$$
\Pr\Bigl[|N(T)| \ge |S| - |T| + \frac{n - |S|}{2^{|T|}} + \varepsilon\Bigr] \le \exp\Bigl(-\frac{2\varepsilon^2}{n - |S|}\Bigr),
$$

and $|N(T)| < |S| + 2n/2^{|T|}$ except with probability at most $\exp(-2n/4^{|T|})$. Moreover $N(T)$ is independent of the graph induced on the vertices outside $T$, and for every set $U$ of vertices outside $T$ with $\Pr[N(T) = U] > 0$, we have $S \setminus T \subseteq U$ and, conditionally on $N(T) = U$, the graph induced on $U$ is distributed as $G(U, 1/2, S \setminus T)$.

## Expansion

Statement prerequisites:

- [Planted clique model, search and detection problems](planted-clique-model.md)

Proof prerequisites:

- [Hoeffding's inequality for averages of bounded variables](../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-avg-sub-ge-le.md)

## Sources

- Noga Alon, Michael Krivelevich and Benny Sudakov, "Finding a large hidden clique in a random graph", Random Structures & Algorithms 13(3-4), 1998.
