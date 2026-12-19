# Space of a complete black-white pebbling

Let $V$ be a set of vertices with decidable equality (possibly infinite), let $G$ be any directed graph on $V$, let $z \in V$, and let $P = (P_0, \dots, P_\tau)$ be a [complete black-white pebbling](black-white-pebbling.md) of $G$ with target $z$, with [configurations](pebble-configuration.md) $P_t = (B_t, W_t)$ of disjoint finite subsets of $V$. The **space** of $P$ is

$$
\max_{0 \le t \le \tau} |B_t \cup W_t|,
$$

the supremum in $\mathbb{N}$ over $t \in \{0, \dots, \tau\}$ of the number of pebbled vertices in $P_t$, that is, the largest number of pebbles held in any configuration of $P$.

## Remarks

The source's claims beyond the statement above. Nordström (2013), Section 2.3, Definition 2.10, pp. 14-15, defines the space of a complete black-white pebbling for a directed acyclic graph with a unique sink.

## Sources

- J. Nordström, "Pebble games, proof complexity, and time-space trade-offs", *Logical Methods in Computer Science* 9(3:15), 2013, pp. 1-63, doi:10.2168/LMCS-9(3:15)2013, arXiv:1307.3913v3 (Section 2.3, Definition 2.10, pp. 14-15).
