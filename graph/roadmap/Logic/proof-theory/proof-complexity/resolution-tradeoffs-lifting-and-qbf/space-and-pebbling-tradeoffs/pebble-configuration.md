# Configuration of the black-white pebble game

For any set $V$ of vertices (possibly empty or infinite, with no decidable-equality assumption), a **configuration** of the black-white pebble game on $V$ is a pair $(B, W)$ of disjoint finite subsets of $V$: $B$ is the set of vertices carrying a black pebble, $W$ is the set of vertices carrying a white pebble, and $B \cap W = \emptyset$, so no vertex carries both a black pebble and a white pebble. Either or both of $B$ and $W$ may be empty; when $V$ is empty, the only configuration is $(\emptyset, \emptyset)$.

## Remarks

The source's claims beyond the statement above. Nordström (2013), Section 2.3, Definition 2.10, p. 14, states configurations for the vertices of a directed acyclic graph with a unique sink.

## Sources

- J. Nordström, "Pebble games, proof complexity, and time-space trade-offs", *Logical Methods in Computer Science* 9(3:15), 2013, pp. 1-63, doi:10.2168/LMCS-9(3:15)2013, arXiv:1307.3913v3 (Section 2.3, Definition 2.10, p. 14).
