# Seeded extractors, lossless condensers and unbalanced vertex expanders

For random variables $X$ and $Y$ on a finite set $U$, their *statistical difference* is $\Delta(X, Y) = \max_{T \subseteq U} |\Pr[X \in T] - \Pr[Y \in T]|$, and $X$ and $Y$ are *$\varepsilon$-close* if $\Delta(X, Y) \le \varepsilon$. A *$k$-source* is a random variable with [min-entropy](../../../ComputerScience/cryptography/randomness-extraction/guessing-probability-min-entropy-and-collision.md) at least $k$, and $U_d$ denotes a uniform random variable on $\{0,1\}^d$, independent of the source.

- A function $\mathrm{Ext} \colon \{0,1\}^n \times \{0,1\}^d \to \{0,1\}^m$ is a *$(k, \varepsilon)$ extractor* if for every $k$-source $X$ on $\{0,1\}^n$, $\mathrm{Ext}(X, U_d)$ is $\varepsilon$-close to $U_m$. The second argument is the *seed*, $d$ the *seed length* and $m$ the *output length*.
- A function $\mathrm{Con} \colon \{0,1\}^n \times \{0,1\}^d \to \{0,1\}^m$ is a *$k \to_\varepsilon k'$ condenser* if for every $k$-source $X$ on $\{0,1\}^n$, $\mathrm{Con}(X, U_d)$ is $\varepsilon$-close to some $k'$-source. It is *lossless* if $k' = k + d$.
- An extractor or condenser is *explicit* if it is computable in polynomial time.

A function $\Gamma \colon [N] \times [D] \to [M]$ is the neighbor function of a bipartite multigraph with left vertices $[N]$, right vertices $[M]$ and left degree $D$, in which $\Gamma(x, y)$ is the $y$-th neighbor of $x$; for a set $S \subseteq [N]$, $N(S) = \{\Gamma(x, y) : x \in S,\ y \in [D]\}$. A function $\{0,1\}^n \times \{0,1\}^d \to \{0,1\}^m$ is read as such a neighbor function with $N = 2^n$, $D = 2^d$ and $M = 2^m$. For $K \in \mathbb{N}$, the multigraph is an *$(=K, A)$ vertex expander* if every set $S$ of exactly $K$ left vertices has $|N(S)| \ge A \cdot K$, and a *$(K, A)$ vertex expander* if every set $S$ of at most $K$ left vertices has $|N(S)| \ge A \cdot |S|$, that is, if it is an $(=K', A)$ vertex expander for every positive integer $K' \le K$.

## Depends on

- [Guessing probability, min-entropy and collision probability](../../../ComputerScience/cryptography/randomness-extraction/guessing-probability-min-entropy-and-collision.md)

## Sources

- S. P. Vadhan, "Pseudorandomness", *Foundations and Trends in Theoretical Computer Science* 7(1–3) (2012) 1–336, doi:10.1561/0400000010; author copy <https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf>: Definitions 4.3, 5.32, 6.2, 6.9, 6.13 and 6.32, and the reading of a condenser as a bipartite multigraph before Proposition 6.33.
- V. Guruswami, C. Umans and S. Vadhan, "Unbalanced expanders and randomness extractors from Parvaresh–Vardy codes", *Journal of the ACM* 56(4) (2009), article 20, doi:10.1145/1538902.1538904; read as ECCC Report TR06-134, Revision 1, <https://eccc.weizmann.ac.il/report/2006/134/>, in the numbering of that version: Definitions 1.1, 1.2, 1.4 and 1.6.
