# Complete black-white pebbling

Let $V$ be a set of vertices with decidable equality (possibly infinite), let $G$ be any directed graph on $V$ (cycles, self-loops and multiple sinks allowed), and let $z \in V$ be any target vertex (not required to be a sink). A **complete black-white pebbling** of $G$ with target $z$ consists of a natural number $\tau$ (its **time**, the number of moves) and a sequence $P_0, \dots, P_\tau$ of [configurations](pebble-configuration.md) $P_t = (B_t, W_t)$ (pairs of disjoint finite subsets of $V$) indexed by $\{0, \dots, \tau\}$ such that $P_0 = (\emptyset, \emptyset)$, $P_\tau = (\{z\}, \emptyset)$, and $P_{t+1}$ follows from $P_t$ by one [move](pebble-move.md) in $G$ for every $0 \le t < \tau$.

For an arbitrary pair $(G, z)$ no complete black-white pebbling need exist, and no complete black-white pebbling has $\tau = 0$ because $P_0 = (\emptyset, \emptyset)$ and $P_\tau = (\{z\}, \emptyset)$ cannot coincide.

## Remarks

The source's claims beyond the statement above. Nordström (2013), Section 2.3, Definition 2.10, pp. 14-15, defines complete black-white pebblings (also called pebbling strategies) for a directed acyclic graph with a unique sink $z$.

## Sources

- J. Nordström, "Pebble games, proof complexity, and time-space trade-offs", *Logical Methods in Computer Science* 9(3:15), 2013, pp. 1-63, doi:10.2168/LMCS-9(3:15)2013, arXiv:1307.3913v3 (Section 2.3, Definition 2.10, pp. 14-15).
