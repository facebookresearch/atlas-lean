# Bipartite multigraphs from neighbor functions and unbalanced vertex expanders

A function $\Gamma \colon [N] \times [D] \to [M]$ is the neighbor function of a bipartite multigraph with left vertices $[N]$, right vertices $[M]$ and left degree $D$, in which $\Gamma(x, y)$ is the $y$-th neighbor of $x$; for a set $S \subseteq [N]$, $N(S) = \{\Gamma(x, y) : x \in S,\ y \in [D]\}$. A function $\{0,1\}^n \times \{0,1\}^d \to \{0,1\}^m$ is read as such a neighbor function with $N = 2^n$, $D = 2^d$ and $M = 2^m$.

For $K \in \mathbb{N}$, the multigraph is an *$(=K, A)$ vertex expander* if every set $S$ of exactly $K$ left vertices has $|N(S)| \ge A \cdot K$, and a *$(K, A)$ vertex expander* if every set $S$ of at most $K$ left vertices has $|N(S)| \ge A \cdot |S|$, that is, if it is an $(=K', A)$ vertex expander for every positive integer $K' \le K$.

## Depends on

None.

## Sources

- S. P. Vadhan, "Pseudorandomness", *Foundations and Trends in Theoretical Computer Science* 7(1–3) (2012) 1–336, doi:10.1561/0400000010; author copy <https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf>: Definitions 4.3 and 5.32, and the reading of a condenser as a bipartite multigraph before Proposition 6.33.
- V. Guruswami, C. Umans and S. Vadhan, "Unbalanced expanders and randomness extractors from Parvaresh–Vardy codes", *Journal of the ACM* 56(4) (2009), article 20, doi:10.1145/1538902.1538904; read as ECCC Report TR06-134, Revision 1, <https://eccc.weizmann.ac.il/report/2006/134/>, in the numbering of that version: Definitions 1.1 and 1.2.
