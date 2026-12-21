# Upper tail of the number of independent events that occur

Let $\mu$ be a probability
measure and let $E_0, \dots, E_{m-1}$ be mutually independent measurable events, $E_i$ having
probability $p_i$. Then for every $k \in \mathbb{N}$ the probability that at least $k$ of them
occur is the Poisson-binomial upper tail

$$\mu\{\omega : \#\{i : \omega \in E_i\} \ge k\} = \sum_{j = k}^{m} \pi_p(j),$$

where $\pi_p$ is the Poisson-binomial mass function with success probabilities $p$; it is an
empty sum, equal to $0$, when $k > m$.
