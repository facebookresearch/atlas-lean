# Explicit non-bipartite Ramanujan graphs of every degree

For every integer $d \ge 3$, is there a strongly explicit infinite family of connected $d$-regular non-bipartite Ramanujan graphs, all of whose adjacency eigenvalues other than $d$ have absolute value at most $2\sqrt{d-1}$? Explicit families are known when $d - 1$ is a prime power, and bipartite Ramanujan graphs exist for every $d$.

Let $d \ge 3$ and let $G$ be a connected $d$-regular finite graph on $N$ vertices with adjacency eigenvalues $d = \lambda_1 \ge \lambda_2 \ge \dots \ge \lambda_N$. Then $G$ is a *non-bipartite Ramanujan graph* if

$$
\max_{2 \le i \le N} |\lambda_i| \le 2\sqrt{d-1},
$$

which forces $\lambda_N \ne -d$, that is, $G$ is not bipartite. A family $(G_j)_{j \ge 1}$ with $N_j = |V(G_j)| \to \infty$ is *strongly explicit* if $V(G_j)$ is identified with $\{1, \dots, N_j\}$ and there is an algorithm that, given $j$, a vertex $x$ and an index $r \in \{1, \dots, d\}$, outputs the $r$-th neighbor of $x$ in $G_j$ in time polynomial in $\log N_j$. It is *polynomial-time constructible* if a deterministic algorithm, given $j$, outputs the full adjacency list of $G_j$ in time polynomial in $N_j$. A strongly explicit family is polynomial-time constructible, but a polynomial-time construction gives no local neighbor access in time polynomial in $\log N_j$.

**Open question.** For every $d \ge 3$:

1. (strongly explicit) is there a strongly explicit family of connected $d$-regular non-bipartite Ramanujan graphs $G_j$ with $N_j \to \infty$?
2. (polynomial-time, weaker) is there a polynomial-time constructible such family?

## Depends on

- [Is Ramanujan](../expander-graphs/is-ramanujan.md)

## Proof depends on

None.

## What would settle it

A construction for every degree $d \ge 3$, in particular for degrees with $d - 1$ not a prime power such as $d = 7$, settles it positively. A proof that for some $d$ only finitely many connected $d$-regular non-bipartite Ramanujan graphs exist settles it negatively. Interlacing-family methods give [bipartite Ramanujan graphs of every degree and size](../../algebraic-graph-theory/interlacing-families-and-ramanujan-lifts/bipartite-ramanujan-graphs-of-all-sizes.md), and [in polynomial time](../../algebraic-graph-theory/interlacing-families-and-ramanujan-lifts/bipartite-ramanujan-graphs-in-polynomial-time.md), but control only one side of the spectrum.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Lubotzky, Phillips and Sarnak, and independently Margulis, constructed explicit non-bipartite Ramanujan graphs of degree $p + 1$ for primes $p \equiv 1 \pmod 4$, and Morgenstern extended explicit constructions to every degree $q + 1$ with $q$ a prime power. Marcus, Spielman and Srivastava proved existence of bipartite Ramanujan graphs of every degree and asked about the non-bipartite case. As of 2026-12-12, an unrefereed manuscript of September 2026, "Deterministic nonbipartite Ramanujan graphs in every fixed degree", claims polynomial-time adjacency-list constructions of non-bipartite Ramanujan graphs for each fixed degree $d$ and every sufficiently large even order; this would bear on the second question only, not on strongly explicit neighbor access in time polynomial in $\log N_j$, and no refereed acceptance of it is verified here.

## Sources

- A. Lubotzky, R. Phillips and P. Sarnak, "Ramanujan graphs", *Combinatorica* 8 (1988), 261–277.
- M. Morgenstern, "Existence and explicit constructions of $q+1$ regular Ramanujan graphs for every prime power $q$", *Journal of Combinatorial Theory, Series B* 62 (1994).
- A. W. Marcus, D. A. Spielman and N. Srivastava, "Interlacing families I: bipartite Ramanujan graphs of all degrees", *Annals of Mathematics* 182 (2015); arXiv:1304.4132.
- A. W. Marcus, D. A. Spielman and N. Srivastava, "Interlacing families IV: bipartite Ramanujan graphs of all sizes", *SIAM Journal on Computing* 47 (2018); arXiv:1505.08010.
