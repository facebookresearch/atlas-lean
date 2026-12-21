# At the extreme counts the likelihood has no maximum

Let $N$, $m_A$, $m_B$ be natural
numbers, with $L = \max(m_A + m_B - N, 0) < U = \min(m_A, m_B)$, which forces $m_A, m_B \le N$, and
for a real $a$ and a natural number $k$ let $P_a(X = k)$ be the extended hypergeometric probability
$\binom{m_A}{k}\binom{N-m_A}{m_B-k}e^{ka} / \sum_{j=L}^{U}\binom{m_A}{j}\binom{N-m_A}{m_B-j}e^{ja}$
of $k$ for $L \le k \le U$, and $0$ for other $k$. Then:

- $a \mapsto P_a(X = L)$ is strictly decreasing and tends to $1$ as $a \to -\infty$;
- $a \mapsto P_a(X = U)$ is strictly increasing and tends to $1$ as $a \to \infty$.

## Sources

- K. P. Mainali and E. Slud, "CooccurrenceAffinity: An R package for computing a novel metric of affinity in co-occurrence data that corrects for pervasive errors in traditional indices", PLOS ONE 20(1) (2025), e0316650, section "Special handling of the most extreme co-occurrences", which states that at the counts $L$ and $U$ the extended-real-valued maximiser of (2) is $-\infty$ and $+\infty$; the proof is derived here.
