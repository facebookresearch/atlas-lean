# Wasserstein barycenter of probability measures

A Wasserstein barycenter of probability measures $\mu_1, \dots, \mu_m \in \mathcal{P}_2(\mathbb{R}^d)$ with positive weights $w_1, \dots, w_m$ summing to $1$ is a Fréchet mean minimizing the weighted average squared quadratic Wasserstein distance $\sum_{i=1}^m w_i W_2^2(\nu, \mu_i)$.

Let $d \ge 1$, let $m \ge 1$, let $\mu_1, \dots, \mu_m \in \mathcal{P}_2(\mathbb{R}^d)$ be Borel probability measures with finite second moments, and let weights $w_1, \dots, w_m > 0$ satisfy $\sum_{i=1}^m w_i = 1$. A probability measure $\bar{\mu} \in \mathcal{P}_2(\mathbb{R}^d)$ is a **Wasserstein barycenter** of $(\mu_1, \dots, \mu_m)$ with weights $(w_1, \dots, w_m)$ if it minimizes the barycenter functional:

$$
\bar{\mu} \in \arg\min_{\nu \in \mathcal{P}_2(\mathbb{R}^d)} \sum_{i=1}^m w_i\, W_2^2(\nu, \mu_i).
$$

## Sources

- M. Agueh and G. Carlier, [*Barycenters in the Wasserstein space*](https://doi.org/10.1137/100805741), SIAM J. Math. Anal. 43(2) (2011), 904–924: Section 3.
- M. Agueh and G. Carlier, [*Barycenters in the Wasserstein space*](https://doi.org/10.1137/100805741), SIAM J. Math. Anal. 43(2) (2011), 904–924: §1, (1.1), and §2, (2.1)–(2.2).
