# Statistical distance of products and with shared public samples

Distributions are probability mass functions on finite sets, and $\delta(p, q) = \tfrac12 \sum_a |p(a) - q(a)|$ is their statistical distance. A public sample $s$ is drawn from a distribution $\pi$ on a finite set; revealing it means passing to the joint law $(s, x)$ with $x \sim K(s)$, and hiding it means passing to the mixture $\sum_s \pi(s) K(s)$.

1. (Products) For distributions $p_i, q_i$ indexed by a finite set, $\delta(\bigotimes_i p_i, \bigotimes_i q_i) \le \sum_i \delta(p_i, q_i)$, and $\delta(\mu^{\otimes k}, \nu^{\otimes k}) \le k\,\delta(\mu,\nu)$ for every $k \in \mathbb N$. If the coordinates are independent only conditionally on a revealed sample $s \sim \pi$, with laws $P_i(s)$ and $Q_i(s)$, the joint laws satisfy $\delta\big((s, \bigotimes_i P_i(s)), (s, \bigotimes_i Q_i(s))\big) \le \mathbb{E}_{s\sim\pi}\big[\sum_i \delta(P_i(s), Q_i(s))\big]$.
2. (Shared sample) If $s \sim \pi$ is revealed and $x \sim K(s)$ or $x \sim L(s)$, then $\delta\big((s, K(s)), (s, L(s))\big) = \mathbb{E}_{s\sim\pi}[\delta(K(s), L(s))]$ and its square is at most $\mathbb{E}_s[\delta(K(s), L(s))^2]$.
3. (Convexity) Hiding the sample, $\delta(\sum_s \pi(s) K(s), q) \le \sum_s \pi(s)\,\delta(K(s), q)$ for every distribution $q$.
4. (Bounded scores) For $g$ with $|g| \le B$, $|\mathbb{E}_p g - \mathbb{E}_q g| \le 2B\,\delta(p,q)$, and $\sum_a \min(p(a), q(a)) = 1 - \delta(p,q)$.

## Sources

- D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography", version 0.6, 2023.
- A. Sahai and S. Vadhan, "A Complete Problem for Statistical Zero Knowledge", Journal of the ACM 50(2), 2003.
