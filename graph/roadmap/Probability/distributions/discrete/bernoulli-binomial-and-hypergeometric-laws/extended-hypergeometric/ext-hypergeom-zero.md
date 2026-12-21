# Zero affinity gives the hypergeometric distribution

Let $m_A, m_B \le N$, with
$L = \max(m_A + m_B - N, 0)$ and $U = \min(m_A, m_B)$, and for a real $a$ and a natural number $k$
let $P_a(X = k)$ be the extended hypergeometric probability
$\binom{m_A}{k}\binom{N-m_A}{m_B-k}e^{ka} / \sum_{j=L}^{U}\binom{m_A}{j}\binom{N-m_A}{m_B-j}e^{ja}$
of $k$ for $L \le k \le U$, and $0$ for other $k$. For every natural number $k$, $P_0(X = k)$ is the
hypergeometric probability $\binom{m_A}{k}\binom{N-m_A}{m_B-k}/\binom{N}{m_B}$ when $k \le m_B$, and
$0$ when $k > m_B$.

## Sources

- K. P. Mainali and E. Slud, "CooccurrenceAffinity: An R package for computing a novel metric of affinity in co-occurrence data that corrects for pervasive errors in traditional indices", PLOS ONE 20(1) (2025), e0316650, section "The parameter" and Fig 2, which states that for zero affinity the distribution of the number of sites that both species occupy is the hypergeometric null distribution; the proof is derived here.
