# Mass function of the number of independent events that occur

Let $\mu$ be a probability
measure and let $E_0, \dots, E_{m-1}$ be mutually independent measurable events, $E_i$ having
probability $p_i$. Then for every $j \in \mathbb{N}$ the probability that exactly $j$ of them
occur is the Poisson-binomial mass

$$\mu\{\omega : \#\{i : \omega \in E_i\} = j\} =
  \sum_{\substack{A \subseteq \{0, \dots, m-1\} \\ |A| = j}} \prod_{i \in A} p_i
    \prod_{i \notin A} (1 - p_i),$$

which is $0$ for $j > m$.
