# The distribution function decreases strictly in the affinity

Let $N$, $m_A$, $m_B$ be
natural numbers, $L = \max(m_A + m_B - N, 0)$ and $U = \min(m_A, m_B)$, and for a real $a$ and a
natural number $x$ let $F(x, a) = \sum_{k \le x} P_a(X = k)$, where $P_a(X = k)$ is the extended
hypergeometric probability
$\binom{m_A}{k}\binom{N-m_A}{m_B-k}e^{ka} / \sum_{j=L}^{U}\binom{m_A}{j}\binom{N-m_A}{m_B-j}e^{ja}$
of $k$ for $L \le k \le U$ and $0$ for other $k$. For every natural number $x$ with $L \le x < U$,
which forces $m_A, m_B \le N$, the function $a \mapsto F(x, a)$ is strictly decreasing, tends to $1$
as $a \to -\infty$ and tends to $0$ as $a \to \infty$.

## Sources

- K. P. Mainali and E. Slud, "CooccurrenceAffinity: An R package for computing a novel metric of affinity in co-occurrence data that corrects for pervasive errors in traditional indices", PLOS ONE 20(1) (2025), e0316650, section "Advances: The median interval", which states this for $L < x < U$; the proof is derived here.
