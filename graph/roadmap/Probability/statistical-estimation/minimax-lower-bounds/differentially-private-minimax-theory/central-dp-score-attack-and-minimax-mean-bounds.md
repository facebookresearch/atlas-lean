# Central differential privacy minimax risk for low-dimensional mean estimation

Under central $(\varepsilon, \delta)$-DP with $0 < \varepsilon < 1$, $n^{-1} e^{-n\varepsilon} < \delta < n^{-(1+\omega)}$ for fixed $\omega > 0$, and the further conditions of item 1, the minimax squared $\ell_2$ risk for $d$-dimensional sub-Gaussian mean estimation is $\Omega(\sigma^2(d/n + d^2 \log(1/\delta)/(n^2 \varepsilon^2)))$, matched up to a factor $\log(en)$ by truncated Gaussian averaging.

Let $d \ge 1$, $n \ge 1$, $\sigma > 0$, and let $\mathcal{P}(d, \sigma, \Theta)$ denote the class of $d$-dimensional coordinatewise $\sigma$-sub-Gaussian distributions (that is, $\mathbb{E}\exp(\lambda \langle X - \mu, e_k \rangle) \le \exp(\lambda^2 \sigma^2)$ for all $\lambda \in \mathbb{R}$ and $k \in [d]$) with mean $\mu = \mathbb{E}_P[X] \in \Theta = \{\mu \in \mathbb{R}^d : \|\mu\|_\infty < \sigma\}$. Let $\mathcal{M}_{\varepsilon, \delta}$ denote the class of centrally $(\varepsilon, \delta)$-differentially private estimators under single-record replacement adjacency on $(\mathbb{R}^d)^n$.

1. **Minimax lower bound (Cai, Wang, and Zhang 2021, Theorem 3.1).** Let $X_{1:n} = (X_1, \dots, X_n)$ be an i.i.d. sample from $P \in \mathcal{P}(d, \sigma, \Theta)$. Suppose $0 < \varepsilon < 1$, $n^{-1} \exp(-n\varepsilon) < \delta < n^{-(1+\omega)}$ for some fixed constant $\omega > 0$ with $\log(\delta) / \log(n)$ non-increasing in $n$, $d / \log(1/\delta) \gtrsim 1$, and $n \gtrsim \sqrt{d \log(1/\delta)} / \varepsilon$. Then

$$
\inf_{M \in \mathcal{M}_{\varepsilon, \delta}} \sup_{P \in \mathcal{P}(d, \sigma, \Theta)} \mathbb{E}_P\bigl[\|M(X_{1:n}) - \mu(P)\|_2^2\bigr] \gtrsim \sigma^2 \left(\frac{d}{n} + \frac{d^2 \log(1/\delta)}{n^2 \varepsilon^2}\right).
$$

2. **Matching upper bound (arXiv:1902.04495v6, Theorem 3.2, Algorithm 3.1).** Let $0 < \varepsilon \le 1$, $0 < \delta < 1/2$, and let $\mathbf{x}_1, \dots, \mathbf{x}_n$ be i.i.d. from a coordinatewise $\sigma$-sub-Gaussian distribution on $\mathbb{R}^d$ with mean $\mu$, and write $\mu_\infty = \|\mu\|_\infty$. Truncating each coordinate at level $R > 0$, forming the coordinatewise mean $\bar{X}_{R,j} = n^{-1} \sum_{i=1}^n \max(-R, \min(x_{ij}, R))$, and adding $\mathbf{w} \sim \mathcal{N}_d(0, \frac{8 R^2 d \log(1.25/\delta)}{n^2 \varepsilon^2} I_d)$ (the Gaussian mechanism at the sensitivity $2 R \sqrt{d} / n$ of $\bar{X}_R$) yields an $(\varepsilon, \delta)$-differentially private estimator $\hat{\mu} = \bar{X}_R + \mathbf{w}$ satisfying:
   - if $R \ge \mu_\infty + K \sigma \sqrt{\log(en)}$ for a sufficiently large universal constant $K$, then $\mathbb{E}\|\hat{\mu} - \mu\|_2^2 \lesssim \sigma^2 d / n + R^2 d^2 \log(1/\delta) / (n^2 \varepsilon^2)$; in particular, when $\mu_\infty \lesssim \sigma$, the choice $R = \mu_\infty + K \sigma \sqrt{\log(en)}$ gives $\mathbb{E}\|\hat{\mu} - \mu\|_2^2 \lesssim \sigma^2(d / n + d^2 \log(1/\delta) \log(en) / (n^2 \varepsilon^2))$;
   - if $\|\mathbf{x}\|_\infty \le R_0$ almost surely, the same bound holds with $R = R_0$ and no lower bound on $R$: $\mathbb{E}\|\hat{\mu} - \mu\|_2^2 \lesssim \sigma^2 d / n + R_0^2 d^2 \log(1/\delta) / (n^2 \varepsilon^2)$, which is $\sigma^2(d / n + d^2 \log(1/\delta) / (n^2 \varepsilon^2))$ when $R_0 \lesssim \sigma$.

## Depends on

- [Differential privacy](../../../../ComputerScience/cryptography/differential-privacy/differentially-private.md)
- [The Gaussian mechanism](../../../../ComputerScience/cryptography/differential-privacy/gaussian-mechanism-differentially-privat.md)
- [Packing lower bound for pure differential privacy](../../../../ComputerScience/cryptography/differential-privacy/packing-lower-bound-for-pure-differential.md)
- [Packing lower bound for approximate differential privacy](../../../../ComputerScience/cryptography/differential-privacy-lower-bounds/packing-bound-approximate-dp.md)
- [Fingerprinting lemma for estimating a random coin bias](../../../../ComputerScience/cryptography/privacy-accounting-lower-bounds-and-private-learning/fingerprinting-lower-bounds-and-adaptive-data-analysis/fingerprinting-lemma.md)

## Proof depends on

- [The Gaussian mechanism](../../../../ComputerScience/cryptography/differential-privacy/gaussian-mechanism-differentially-privat.md)
- [Packing lower bound for pure differential privacy](../../../../ComputerScience/cryptography/differential-privacy/packing-lower-bound-for-pure-differential.md)
- [Packing lower bound for approximate differential privacy](../../../../ComputerScience/cryptography/differential-privacy-lower-bounds/packing-bound-approximate-dp.md)
- [Fingerprinting lemma for estimating a random coin bias](../../../../ComputerScience/cryptography/privacy-accounting-lower-bounds-and-private-learning/fingerprinting-lower-bounds-and-adaptive-data-analysis/fingerprinting-lemma.md)

## Sources

- T. T. Cai, Y. Wang, and L. Zhang, *The cost of privacy: Optimal rates of convergence for parameter estimation with differential privacy*, Annals of Statistics 49 (2021), 2825–2850, [DOI:10.1214/21-AOS2058](https://doi.org/10.1214/21-AOS2058) ([arXiv:1902.04495v5](https://arxiv.org/abs/1902.04495v5)), Section 3.1 (Theorem 3.1); revised as *The cost of privacy: Rates of convergence for parameter estimation with differential privacy*, [arXiv:1902.04495v6](https://arxiv.org/abs/1902.04495v6) (18 September 2026), Section 3.1 (Theorem 3.1) and Section 3.2 (Algorithm 3.1 and Theorem 3.2).
