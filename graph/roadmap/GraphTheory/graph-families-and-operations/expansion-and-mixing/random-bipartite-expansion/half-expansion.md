# A finite half-probability criterion for simultaneous bipartite expansion

Let $N>0$, $D\ge3$ and let $K$ be a natural cutoff with $(D-2)K\le N$. Sample the entire
labeled table uniformly: the $ND$ endpoints are independent uniform right vertices, with
replacement. Put $m_k=(D-2)k-1$ for $1\le k\le K$. If twice the sum over these $k$ of
$\binom Nk\binom N{m_k}(m_k^D)^k(N^D)^{N-k}$ is at most $(N^D)^N$, then with probability
at least one half **every** left set with at most $K$ members reaches at least $(D-2)|S|$ distinct
neighbors. A failed $k$-set fits inside some right set of exactly $m_k$ vertices. The bounds
ensure $1\le(D-2)k$ and $k\le N$ in this sum, so the differences are nonnegative.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.1, Theorem 4.4 and proof, pp. 82–83: Vadhan bounds failures by counting repeats. Here a different sufficient finite criterion counts tables whose k rows land within a fixed target of size (D−2)k−1, then unions over rows, targets and k; the differences are nonnegative in the stated range.
