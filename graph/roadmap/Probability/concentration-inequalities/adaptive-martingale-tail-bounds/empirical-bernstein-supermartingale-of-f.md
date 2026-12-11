# Empirical-Bernstein supermartingale from a one-step bound

Let $\mu$ be a probability
measure with a filtration $(\mathcal{F}_n)_{n \ge 0}$, and let $a, b, \lambda, \psi$ be real
numbers such that $\exp(\lambda x - \psi x^2) \le 1 + \lambda x$ for every real $x \ge -(b - a)$.
Let $(X_i)_{i \ge 0}$ and $(\hat X_i)_{i \ge 0}$ be real random variables such that each $X_i$ is
$\mathcal{F}_{i+1}$-measurable, each $\hat X_i$ is $\mathcal{F}_i$-measurable, and
$X_i \in [a, b]$ and $\hat X_i \in [a, b]$ almost surely. Write
$S_n = \sum_{i < n} (X_i - \mathbb{E}[X_i \mid \mathcal{F}_i])$ and
$V_n = \sum_{i < n} (X_i - \hat X_i)^2$. Then the process $M_n = \exp(\lambda S_n - \psi V_n)$
is a supermartingale for $(\mathcal{F}_n)$ under $\mu$: each $M_n$ is
$\mathcal{F}_n$-measurable and integrable, and $\mathbb{E}[M_k \mid \mathcal{F}_n] \le M_n$
almost surely whenever $n \le k$.

## Sources

- S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric, nonasymptotic confidence sequences*, Ann. Statist. 49(2), 1055–1080 (2021), DOI 10.1214/20-AOS1991. [arXiv:1810.08240v9](https://arxiv.org/pdf/1810.08240v9), Appendix A.8, proof of Theorem 4, displays (89) and (90) (states the supermartingale property for $[a, b] = [0, 1]$, $\lambda \in [0, 1)$ and the coefficient $\psi_E(\lambda)$ with $c = 1$); the source does not state the form with a general coefficient satisfying the one-step bound.
