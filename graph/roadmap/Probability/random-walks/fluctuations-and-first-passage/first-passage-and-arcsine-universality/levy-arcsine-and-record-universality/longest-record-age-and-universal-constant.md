# Longest record age and the universal Poisson–Dirichlet constant

For any continuous symmetric i.i.d. random walk of $n$ steps, the rescaled longest record age $\ell_{\max}(n) / n$ converges to the largest fragment of $\operatorname{PD}(1/2, 0)$, with universal expected fraction $c_{\mathrm{RW}} \approx 0.626508$.

Let $(X_j)_{j \ge 1}$ be i.i.d. real-valued random variables with a continuous symmetric distribution, and let $\ell_{\max}(n) = \max_{1 \le j \le M_n} \ell_j$ be the duration of the longest-lasting upper record up to step $n$ (including the ongoing last record age $\ell_{M_n}$).

**Exact generating function.** For every integer $L \ge 0$ and every complex $s$ with $|s| < 1$,

$$
\sum_{n=0}^{\infty} \mathbb{P}(\ell_{\max}(n) \le L)\,s^n = \frac{\sum_{k=0}^L q_k s^k}{1 - \sum_{k=1}^L f_k s^k},
$$

where $q_k = \binom{2k}{k} 4^{-k}$ and $f_k = q_{k-1} - q_k$ ($k \ge 1$). The denominator is nonzero for every $|s| < 1$ because $|\sum_{k=1}^L f_k s^k| \le \sum_{k=1}^L f_k = 1 - q_L < 1$.

**Asymptotic scaling and universal constant.** As $n \to \infty$, the rescaled longest record age $\ell_{\max}(n) / n$ converges in distribution to the largest fragment of a Poisson–Dirichlet$(1/2, 0)$ partition on $[0, 1]$, and its expected fraction converges to the universal constant

$$
\lim_{n \to \infty} \frac{\mathbb{E}[\ell_{\max}(n)]}{n} = \int_0^{\infty} \frac{dz}{1 + e^z \sqrt{\pi z}\,\operatorname{erf}(\sqrt{z})} = \int_0^{\infty} \frac{2y\,dy}{1 + \sqrt{\pi}\,y e^{y^2} \operatorname{erf}(y)} \approx 0.626508.
$$

## Depends on

- [Universal joint law of record ages for continuous symmetric random walks](universal-joint-record-age-law.md)

## Proof depends on

- [Universal joint law of record ages for continuous symmetric random walks](universal-joint-record-age-law.md)

## Sources

- J. Pitman and M. Yor, *The two-parameter Poisson–Dirichlet distribution derived from a stable subordinator*, Ann. Probab. 25(2) (1997), 855–900, [Project Euclid](https://doi.org/10.1214/aop/1024404422).
- S. N. Majumdar and R. M. Ziff, *Universal record statistics of random walks and Lévy flights*, Phys. Rev. Lett. 101 (2008), 050601, [APS](https://doi.org/10.1103/PhysRevLett.101.050601).
- C. Godrèche, S. N. Majumdar, and G. Schehr, *Universal statistics of longest lasting records of random walks and Lévy flights*, J. Phys. A: Math. Theor. 47 (2014), 255001, Section 3, [IOP](https://doi.org/10.1088/1751-8113/47/25/255001).
