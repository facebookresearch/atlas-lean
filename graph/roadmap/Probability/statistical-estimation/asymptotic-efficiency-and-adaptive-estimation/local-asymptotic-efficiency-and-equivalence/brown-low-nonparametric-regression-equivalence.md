# Brown–Low asymptotic equivalence of nonparametric regression and Gaussian white noise

Over a Hölder ball $\Sigma(\beta, L, M)$ on $[0, 1]$ with smoothness $\beta > 1/2$, the fixed-design Gaussian nonparametric regression experiment $Y_{n,i} = f(i/n) + \sigma(i/n)\varepsilon_i$ ($i = 1, \dots, n$) is asymptotically equivalent in global Le Cam distance to the Gaussian white noise experiment $dY_t = f(t)\,dt + n^{-1/2}\sigma(t)\,dW_t$.

Let $\beta > 1/2$, $L > 0$, $M > 0$, and let $\Sigma(\beta, L, M)$ be the Hölder ball of functions $f : [0, 1] \to \mathbb{R}$ satisfying $\|f\|_\infty \le M$ and, writing $k = \lceil \beta \rceil - 1$ for the largest integer strictly less than $\beta$ (so $k = 0$ when $1/2 < \beta \le 1$), $f$ is $k$-times differentiable with $|f^{(k)}(x) - f^{(k)}(y)| \le L |x - y|^{\beta - k}$ for all $x, y \in [0, 1]$. Let $\sigma : [0, 1] \to [\sigma_{\min}, \sigma_{\max}]$ ($0 < \sigma_{\min} \le \sigma_{\max} < \infty$) be a known variance function satisfying a Hölder condition of order $\gamma > 1/2$.

For each $n \ge 1$, define two statistical experiments indexed by the common infinite-dimensional parameter space $\Theta = \Sigma(\beta, L, M)$:

1. $\mathcal{E}_n$: observation of $Y_{n,1}, \dots, Y_{n,n}$ with $Y_{n,i} = f(i/n) + \sigma(i/n)\varepsilon_i$ where $\varepsilon_1, \dots, \varepsilon_n \stackrel{\mathrm{i.i.d.}}{\sim} N(0, 1)$.
2. $\mathcal{G}_n$: the Gaussian white noise experiment observing $(Y_t)_{t \in [0, 1]}$ solving $dY_t = f(t)\,dt + n^{-1/2}\sigma(t)\,dW_t$, where $(W_t)_{t \in [0, 1]}$ is standard Brownian motion on $[0, 1]$.

Then $\mathcal{E}_n$ and $\mathcal{G}_n$ are globally asymptotically equivalent in Le Cam distance:

$$
\lim_{n \to \infty} \Delta(\mathcal{E}_n, \mathcal{G}_n) = 0.
$$

The threshold $\beta > 1/2$ is sharp: Brown and Low (1996, Section 5) show that asymptotic equivalence fails for $\beta \le 1/2$ because discrete sampling at $i/n$ misses local spikes of width $o(1/n)$ that white noise detects.

## Expansion

The statement differs from the settled [Brown–Low asymptotic equivalence of homoscedastic Gaussian regression on a uniform design and white noise](brown-low-equivalence-for-homoscedastic-regression.md) in three clauses, and no source read states the theorem in the node's form. A good expansion adds a settled page for each of the following steps, or a source that states the node's theorem.

1. *Design points $i/n$.* The node samples at $i/n$; Brown and Low's deterministic scheme (1.1) with $H$ uniform samples at $i/(n+1)$.
2. *Non-constant variance function.* The node lets $\sigma$ vary, Hölder of order $\gamma > 1/2$ with values in $[\sigma_{\min}, \sigma_{\max}]$. Brown and Low's Theorem 4.1 covers a non-constant $\sigma$ only under their condition (4.1), $\sigma^2$ absolutely continuous with $|\tfrac{d}{dt} \ln \sigma| \le C_1$, and its proof needs pages not yet written: mutual absolute continuity and the likelihood ratio of [white-noise laws with a variance function](white-noise-experiment-with-a-variance-function.md), their total-variation formula (2.2) for a non-constant variance function, the sufficiency and law of the weighted bin integrals (4.6)–(4.7), and the Hellinger distance between two normal laws (3.7). The step for product measures, (3.5) with (3.6), is item 3 of [Subadditivity and tensorization of Le Cam deficiency for product experiments](../../minimax-lower-bounds/comparison-of-statistical-experiments/le-cam-deficiency-and-torgersen-comparison/product-experiment-deficiency-subadditivity.md). [Girsanov's theorem for bounded progressive drift](../../../stochastic-calculus/it-s-formula/girsanov-change-of-measure-for-bounded-drift.md) is a lead for the likelihood ratio.
3. *Smoothness classes with $\beta \ge 1$.* [Hölder classes of exponent between one half and one satisfy Brown and Low's uniform smoothness condition](holder-classes-satisfy-the-uniform-smoothness-condition.md) covers exponents $1/2 < \alpha < 1$; the node's ball $\Sigma(\beta, L, M)$ with $\beta \ge 1$ needs a page showing that it satisfies the uniform smoothness condition (4.5).

Leads: L. D. Brown and M. G. Low (1996), Theorem 4.1 and Remark 4.1; L. D. Brown, T. T. Cai, M. G. Low and C.-H. Zhang, "Asymptotic equivalence theory for nonparametric regression with random design", *Annals of Statistics* 30(3) (2002), 688–707, [DOI:10.1214/aos/1028674838](https://doi.org/10.1214/aos/1028674838); M. Reiß, "Asymptotic equivalence for nonparametric regression with multivariate and random design", *Annals of Statistics* 36(4) (2008), 1957–1982, [DOI:10.1214/07-AOS525](https://doi.org/10.1214/07-AOS525).

## Depends on

- [Le Cam pseudometric and experiment types](../../minimax-lower-bounds/comparison-of-statistical-experiments/le-cam-deficiency-and-torgersen-comparison/le-cam-pseudometric.md)
- [Asymptotic equivalence of sequences of experiments](asymptotic-equivalence-of-experiments.md)
- [Deterministic-design Gaussian nonparametric regression experiment](deterministic-design-gaussian-regression-experiment.md)
- [Gaussian white-noise experiment with a variance function](white-noise-experiment-with-a-variance-function.md)

## Proof depends on

- [Brown–Low asymptotic equivalence of homoscedastic Gaussian regression on a uniform design and white noise](brown-low-equivalence-for-homoscedastic-regression.md)
- [Hölder classes of exponent between one half and one satisfy Brown and Low's uniform smoothness condition](holder-classes-satisfy-the-uniform-smoothness-condition.md)
- [Subadditivity and tensorization of Le Cam deficiency for product experiments](../../minimax-lower-bounds/comparison-of-statistical-experiments/le-cam-deficiency-and-torgersen-comparison/product-experiment-deficiency-subadditivity.md)

## Sources

- L. D. Brown and M. G. Low, "Asymptotic equivalence of nonparametric regression and white noise", *Annals of Statistics* 24(6) (1996), 2384–2398, Theorem 4.1 and Section 5, [DOI:10.1214/aos/1032181159](https://doi.org/10.1214/aos/1032181159).
- I. Grama and M. Nussbaum, "Asymptotic equivalence for nonparametric generalized linear models", *Probability Theory and Related Fields* 111(2) (1998), 167–214, [DOI:10.1007/s004400050166](https://doi.org/10.1007/s004400050166).
