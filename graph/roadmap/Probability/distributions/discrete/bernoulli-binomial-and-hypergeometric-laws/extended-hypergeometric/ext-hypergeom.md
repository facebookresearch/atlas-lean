# The extended hypergeometric distribution

For natural numbers $N$, $m_A$, $m_B$, a real
$\alpha$ and a natural number $k$, with $L = \max(m_A + m_B - N, 0)$ and $U = \min(m_A, m_B)$, the
value at $k$ is

$$\frac{\binom{m_A}{k}\binom{N-m_A}{m_B-k}e^{k\alpha}}
{\sum_{j=L}^{U}\binom{m_A}{j}\binom{N-m_A}{m_B-j}e^{j\alpha}}$$

for $L \le k \le U$, and $0$ for every other $k$. The subtractions are those of the natural numbers,
which cut off at $0$. For $m_A, m_B \le N$ every term of the sum is positive, and these values are
the probabilities of the extended hypergeometric distribution on $\{L, \dots, U\}$; otherwise no $k$
satisfies $L \le k \le U$, and every value is $0$.

## Sources

- introduced here, for the distribution (2) of K. P. Mainali and E. Slud, "CooccurrenceAffinity: An R package for computing a novel metric of affinity in co-occurrence data that corrects for pervasive errors in traditional indices", PLOS ONE 20(1) (2025), e0316650, section "The parameter", which is defined there for the number of sites that two species both occupy, out of $N$ sites, the first species occupying $m_A$ of them and the second $m_B$.
