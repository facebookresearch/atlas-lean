# The median interval

Let $N$, $m_A$, $m_B$ be natural numbers, $L = \max(m_A + m_B - N, 0)$
and $U = \min(m_A, m_B)$, and for a real $a$ and a natural number $x$ let
$F(x, a) = \sum_{k \le x} P_a(X = k)$, where $P_a(X = k)$ is the extended hypergeometric probability
$\binom{m_A}{k}\binom{N-m_A}{m_B-k}e^{ka} / \sum_{j=L}^{U}\binom{m_A}{j}\binom{N-m_A}{m_B-j}e^{ja}$
of $k$ for $L \le k \le U$ and $0$ for other $k$, and $G(x, a) = \sum_{k=x}^{U} P_a(X = k)$. Call
$x$ a median of $X$ under $a$ when $F(x, a) \ge 1/2$ and $G(x, a) \ge 1/2$. For every natural number
$x$ with $L < x < U$, which forces $m_A, m_B \le N$:

- there are unique reals $a_-$ and $a_+$ with $F(x - 1, a_-) = 1/2$ and $F(x, a_+) = 1/2$, and
  $a_- < a_+$;
- for every real $a$, $x$ is a median of $X$ under $a$ exactly when $F(x, a) \ge 1/2$ and
  $F(x - 1, a) \le 1/2$;
- the set of the $a$ under which $x$ is a median of $X$ is the closed interval $[a_-, a_+]$, and its
  interior is the open interval $(a_-, a_+)$.

## Sources

- K. P. Mainali and E. Slud, "CooccurrenceAffinity: An R package for computing a novel metric of affinity in co-occurrence data that corrects for pervasive errors in traditional indices", PLOS ONE 20(1) (2025), e0316650, section "Advances: The median interval", (3), which states, for $L < x < U$, that the largest open interval of the parameters under which $x$ is a quantile of order $p$ is $(F(x-1,\cdot)^{-1}(p), F(x,\cdot)^{-1}(p))$, and calls it for $p = 1/2$ the median interval; the characterization of medians, the closed interval and the proofs are derived here.
