# Delete one vertex of the prescribed current degree parity

Let $G$ be a simple undirected graph on any vertex type $V$, with decidable equality and
adjacency, and $S\subseteq V$ a finite starting set. The vertices still present in a position
$T\subseteq V$ span the induced graph $G[T]$. A move by either player removes exactly one
$v\in T$, with odd degree in $G[T]$ if the Boolean flag is true and even degree otherwise.
The graph then induced on $T\setminus\{v\}$ retains precisely the edges between survivors.
The player without a move loses.

## Sources

- O. Krüger, [*Analysis of Odd/odd vertex removal games on special graphs*](https://arxiv.org/pdf/1304.7997v1), arXiv:1304.7997v1 (30 April 2013), §1.1, pp. 2–3, for the deletion rules.
