# Black pebbling price

Let $V$ be a set of vertices with decidable equality (possibly infinite), let $G$ be any directed graph on $V$ (cycles, self-loops and multiple sinks allowed), and let $z \in V$ be any target vertex (not required to be a sink). A [complete black-white pebbling](black-white-pebbling.md) $P = (P_0, \dots, P_\tau)$ of $G$ with target $z$ is a sequence of [configurations](pebble-configuration.md) $P_t = (B_t, W_t)$ (pairs of disjoint finite subsets of $V$) with $P_0 = (\emptyset, \emptyset)$ and $P_\tau = (\{z\}, \emptyset)$ in which each $P_{t+1}$ follows from $P_t$ by one [move](pebble-move.md) in $G$ ($0 \le t < \tau$); it is a [black pebbling](black-pebbling.md) when $W_t = \emptyset$ for every $0 \le t \le \tau$, and its [space](black-white-pebbling-space.md) is $\max_{0 \le t \le \tau} |B_t \cup W_t|$.

The **black pebbling price** $\mathit{Peb}(G, z)$ is the infimum in $\mathbb{N}$ of the set of spaces of all complete black pebblings of $G$ with target $z$: the least space of such a pebbling when one exists, and $0$ when no complete black pebbling of $G$ with target $z$ exists.

## Remarks

On a finite acyclic directed graph (no vertex reaches itself by a directed walk of positive length), a complete black pebbling with target $z$ exists and the black pebbling price is attained as a minimum ([The pebbling prices are minima](../is-least-bw-pebbling-price-and-black-peb.md)).

The source's claims beyond the statement above. Nordström (2013), Section 2.3, Definition 2.10, pp. 14-15, defines the black pebbling price $\mathit{Peb}(G)$ for a directed acyclic graph $G$ with a unique sink $z$, and Section 2.3, p. 14, notes that it captures the memory space (number of registers) needed to carry out the deterministic straight-line computation described by $G$.

## Sources

- J. Nordström, "Pebble games, proof complexity, and time-space trade-offs", *Logical Methods in Computer Science* 9(3:15), 2013, pp. 1-63, doi:10.2168/LMCS-9(3:15)2013, arXiv:1307.3913v3 (Section 2.3, Definition 2.10, pp. 14-15; Section 2.3, p. 14).
