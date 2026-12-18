# Outside vertices have at most 5|S|/8 neighbors in the planted clique

Let $n \ge 1$ and let $S$ be a nonempty set of vertices of $\{1, \dots, n\}$, and draw the graph from the [planted-clique model](planted-clique-model.md) $G(n, 1/2, S)$ conditioned on $S$. Then the probability that some vertex $v \notin S$ has strictly more than $\tfrac58 |S|$ neighbours in $S$ is at most

$$n\,e^{-|S|/32},$$

the cardinalities being read as real numbers.

## Sources

- Noga Alon, Michael Krivelevich and Benny Sudakov, "Finding a large hidden clique in a random graph", Random Structures & Algorithms 13(3-4), 1998.
