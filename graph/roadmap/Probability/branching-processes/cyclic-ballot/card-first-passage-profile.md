# First-passage words with prescribed offspring counts

Fix a positive alphabet size
$b$, $n>0$, and multiplicities $m_j$ for $0\le j\lt b$ with $\sum m_j=n$ and
$k+\sum jm_j=n$, where $k>0$. The number of words with these counts whose exploration queue
started at $k$ first empties at its last step is $\frac{k}{n}\binom{n}{m_0,\dots,m_{b-1}}$.

## Sources

- J. Pitman, *Enumerations of trees and forests related to branching processes and random walks*, [§5, (30)–(31), p. 15](https://statistics.berkeley.edu/sites/default/files/tech-reports/482.pdf#page=15), for words of fixed type with increments bounded below by $-1$.
