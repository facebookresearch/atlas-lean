# Star separation in a derived DAG

Let $G$ be one of the derived directed acyclic graphs of a max-linear Bayesian network and let $K$ be the conditioning set. A path between distinct vertices $i,j\notin K$ is $*$-connecting relative to $K$ if, possibly after interchanging $i$ and $j$, its directed edges have one of the following five forms in $G$:

- $j\to i$;
- $j\leftarrow u\to i$;
- $j\to k\leftarrow i$;
- $j\leftarrow u\to k\leftarrow i$;
- $j\leftarrow u\to k\leftarrow v\to i$.

Vertices in each displayed path are distinct; $k$ belongs to $K$ and every other vertex in the path is outside $K$. The arrows are edges of the **derived** graph, so they need not be single edges of the original network. For pairwise disjoint vertex sets $I,J,K$, write $I\perp_* J\mid K$ in $G$ when no such path joins any $i\in I$ to any $j\in J$. In particular, separation holds if either endpoint set is empty.

With the conditional reachability graph this is reachability separation; with the critical graph it is critical separation; with the source graph for a possible context it is source separation. The path test is the same in all three cases.

## Depends on

- [Conditional reachability and critical DAGs of a max-linear network](max-linear-conditional-reachability-and-critical-dags.md)
- [Source DAG of a possible max-linear context](max-linear-source-dag.md)

## Proof depends on

None; this is a definition.

## Sources

- C. Améndola, C. Klüppelberg, S. L. Lauritzen, and N. M. Tran, *Conditional independence in max-linear Bayesian networks*, Annals of Applied Probability 32 (2022), 1–45, [DOI:10.1214/21-AAP1670](https://doi.org/10.1214/21-AAP1670), Definitions 5.4–5.7 and Figure 13.
