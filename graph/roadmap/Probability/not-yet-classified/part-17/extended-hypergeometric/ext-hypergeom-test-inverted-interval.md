# The test-inverted confidence interval

Let $m_A, m_B \le N$, $L = \max(m_A + m_B - N, 0)$,
$U = \min(m_A, m_B)$ and $\gamma > 0$, and for a real $a$ and natural numbers $k$, $x$ let
$P_a(X = k)$ be the extended hypergeometric probability
$\binom{m_A}{k}\binom{N-m_A}{m_B-k}e^{ka} / \sum_{j=L}^{U}\binom{m_A}{j}\binom{N-m_A}{m_B-j}e^{ja}$
of $k$ for $L \le k \le U$ and $0$ for other $k$, $F(x, a) = \sum_{k \le x} P_a(X = k)$ and
$G(x, a) = \sum_{k=x}^{U} P_a(X = k)$. The equal-tailed test of level $\gamma$ of the parameter
value $a_0$ rejects $x$ when $F(x, a_0) \le \gamma/2$ or $G(x, a_0) \le \gamma/2$, and the
confidence set of $x$ is $C(x) = \{a : F(x, a) > \gamma/2,\ G(x, a) > \gamma/2\}$, the $a_0$ whose
test does not reject $x$. Then:

- for reals $a < b$ and $L \le x < y \le U$, $P_b(X = x)/P_a(X = x) < P_b(X = y)/P_a(X = y)$;
- for every real $a_0$, the set of the natural numbers $x$ with $F(x, a_0) \le \gamma/2$ contains,
  with each of its elements $x$, every natural number $y \le x$, and the set of the $x$ with
  $G(x, a_0) \le \gamma/2$ contains, with each of its elements $x$, every natural number $y \ge x$;
- for every natural number $x$, $C(x)$ contains every real between two of its elements;
- for every real $a$, $\sum_{x \in \{L, \dots, U\},\ a \in C(x)} P_a(X = x) \ge 1 - \gamma$.

## Sources

- K. P. Mainali and E. Slud, "CooccurrenceAffinity: An R package for computing a novel metric of affinity in co-occurrence data that corrects for pervasive errors in traditional indices", PLOS ONE 20(1) (2025), e0316650, section "Advances: Four types of confidence intervals", (4), which states, for this family, the monotone likelihood ratio, that the equal-tailed test rejects for $X \le k_1$ or $X \ge k_2$, that the inverted confidence set is an interval and that its probability of covering the parameter is at least $1 - \gamma$; the proofs are derived here.
