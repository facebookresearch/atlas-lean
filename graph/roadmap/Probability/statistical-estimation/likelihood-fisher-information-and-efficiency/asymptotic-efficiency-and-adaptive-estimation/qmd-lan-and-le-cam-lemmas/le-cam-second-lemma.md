# Le Cam's second lemma

For product measures $P_n = \bigotimes_{i=1}^{k_n} P_{n,i}$ and $Q_n = \bigotimes_{i=1}^{k_n} Q_{n,i}$ with uniformly negligible Hellinger-ratio increments $W_{n,i}$ satisfying $\sum_i W_{n,i} \xrightarrow{d} N(-\frac{1}{4}\sigma^2, \sigma^2)$ and $\sum_i W_{n,i}^2 \xrightarrow{P_n} \sigma^2$, the log-likelihood ratio converges to $N(-\frac{1}{2}\sigma^2, \sigma^2)$ and $Q_n \lhd\rhd P_n$.

For each $n \ge 1$, let $k_n \ge 1$ and let $P_n = \bigotimes_{i=1}^{k_n} P_{n,i}$ and $Q_n = \bigotimes_{i=1}^{k_n} Q_{n,i}$ be product probability measures on $\prod_{i=1}^{k_n} (\mathcal{X}_{n,i}, \mathcal{A}_{n,i})$. Let $\mu_{n,i} = P_{n,i} + Q_{n,i}$ with densities $p_{n,i} = dP_{n,i}/d\mu_{n,i}$ and $q_{n,i} = dQ_{n,i}/d\mu_{n,i}$, and define on the product space

$$
W_{n,i}(x_i) = \begin{cases} 2\left(\sqrt{\dfrac{q_{n,i}(x_i)}{p_{n,i}(x_i)}} - 1\right), & p_{n,i}(x_i) > 0, \\ 0, & p_{n,i}(x_i) = 0. \end{cases}
$$

Suppose that for some constant $\sigma^2 \ge 0$:

1. $\sum_{i=1}^{k_n} Q_{n,i}(\{p_{n,i} = 0\}) \to 0$ as $n \to \infty$;
2. $\max_{1 \le i \le k_n} P_{n,i}(|W_{n,i}| > \varepsilon) \to 0$ for every $\varepsilon > 0$;
3. under $P_n$, $\sum_{i=1}^{k_n} W_{n,i} \xrightarrow{d} N(-\frac{1}{4}\sigma^2, \sigma^2)$ and $\sum_{i=1}^{k_n} W_{n,i}^2 \xrightarrow{P_n} \sigma^2$.

Then the log-likelihood ratio $\Lambda_n = \log \frac{dQ_n}{dP_n}$ (with $\log 0 = -\infty$) satisfies

$$
\Lambda_n - \sum_{i=1}^{k_n} W_{n,i} + \frac{1}{4}\sum_{i=1}^{k_n} W_{n,i}^2 \xrightarrow{P_n} 0,
$$

whence $\Lambda_n \xrightarrow{d} N(-\frac{1}{2}\sigma^2, \sigma^2)$ under $P_n$, and $(P_n)$ and $(Q_n)$ are mutually contiguous ($Q_n \lhd P_n$ and $P_n \lhd Q_n$).

## Proof sketch

On the event $E_n = \bigcap_{i=1}^{k_n} \{|W_{n,i}| \le 1\}$, we have $1 + \frac{1}{2}W_{n,i} \ge \frac{1}{2} > 0$, so $q_{n,i}/p_{n,i} = (1 + \frac{1}{2}W_{n,i})^2 > 0$ and $\Lambda_n = \sum_{i=1}^{k_n} 2\log(1 + \frac{1}{2}W_{n,i})$ holds $P_n$-a.s. on $E_n$. Because the independent row summands $(W_{n,i})$ satisfy uniform asymptotic negligibility (2) and their row sums converge in distribution to a normal law (an infinitely divisible limit with zero Lévy jump measure), the classical Lindeberg–Feller / normal convergence criterion forces $\sum_{i=1}^{k_n} P_{n,i}(|W_{n,i}| > \varepsilon) \to 0$ for every $\varepsilon > 0$; by union bound, $\max_{1 \le i \le k_n} |W_{n,i}| \xrightarrow{P_n} 0$ and hence $P_n(E_n) \to 1$.

Applying the Taylor remainder bound $|\log(1 + u) - (u - \frac{1}{2}u^2)| \le |u|^3$ for $|u| \le 1/2$ to $u = \frac{1}{2}W_{n,i}$ yields on $E_n$:

$$
\left|\Lambda_n - \sum_{i=1}^{k_n} W_{n,i} + \frac{1}{4}\sum_{i=1}^{k_n} W_{n,i}^2\right| \le \frac{1}{4} \left(\max_{1 \le i \le k_n} |W_{n,i}|\right) \sum_{i=1}^{k_n} W_{n,i}^2 \xrightarrow{P_n} 0.
$$

By Slutsky's theorem and assumption (3), $\Lambda_n \xrightarrow{d} N(-\frac{1}{4}\sigma^2 - \frac{1}{4}\sigma^2, \sigma^2) = N(-\frac{1}{2}\sigma^2, \sigma^2)$ under $P_n$. Since $\mathbb{E}[\exp(N(-\frac{1}{2}\sigma^2, \sigma^2))] = 1$, Le Cam's first lemma gives $Q_n \lhd P_n$, and by symmetry of the Gaussian exponential tilt (under $Q_n$, $-\Lambda_n \xrightarrow{d} N(-\frac{1}{2}\sigma^2, \sigma^2)$) we also have $P_n \lhd Q_n$.

## Depends on

- [Contiguity of sequences of measures](../../contiguity-and-le-cam-s-lemmas/is-contiguous.md)
- [Radon–Nikodym derivative as a ratio of densities](../../../../../MeasureTheory/absolute-continuity-densities/radon-nikodym-theorem/rn-deriv-eq-div-rn-deriv-add.md)
- [Hellinger distance](../../../../convergence-of-measures/distances-between-probability-measures/hellinger-distance/hellinger-dist.md)

## Proof depends on

- [Le Cam's first lemma (general contiguity characterization)](le-cam-first-lemma-general.md)
- [Exponential tilting of a centered Gaussian](../../contiguity-and-le-cam-s-lemmas/gaussian-real-with-density-exp.md)
- [Hellinger distance](../../../../convergence-of-measures/distances-between-probability-measures/hellinger-distance/hellinger-dist.md)

## Sources

- L. Le Cam, "Locally asymptotically normal families of distributions", *University of California Publications in Statistics* 3 (1960), 37–98.
- L. Le Cam and G. L. Yang, *Asymptotics in Statistics: Some Basic Concepts*, 2nd ed., Springer, 2000, Chapter 3, Section 3.1, [DOI:10.1007/978-1-4612-1166-2](https://doi.org/10.1007/978-1-4612-1166-2).
- A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Chapter 6 and Theorem 7.2, [DOI:10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256).
