# Bin increments are sufficient for white noise with a step drift

When the mean function of a Gaussian white-noise observation with constant noise level is constant on each bin $[(i-1)/n, i/n)$, the rescaled bin increments $S_i = n\bigl(Y(i/n) - Y((i-1)/n)\bigr)$ form a sufficient statistic, and they are independent normal variables with means the bin values of the mean function.

Let $n \ge 1$ be an integer, let $\varepsilon > 0$, and write $\xi_i = i/n$ for $i = 0, 1, \dots, n$. Let $\Theta$ be a nonempty set and, for each $\theta \in \Theta$, let $c_1(\theta), \dots, c_n(\theta) \in \mathbb{R}$ and let $\mu_\theta : [0, 1] \to \mathbb{R}$ be a function with $\mu_\theta(t) = c_i(\theta)$ for $\xi_{i-1} \le t < \xi_i$, $i = 1, \dots, n$. Let $P_{\mu_\theta, \varepsilon}$ be the law on $C([0, 1])$ of the white-noise process $Y_t = \int_0^t \mu_\theta(s)\,ds + \varepsilon W_t$, $t \in [0, 1]$, where $(W_t)_{t \in [0, 1]}$ is a standard Brownian motion. For $y \in C([0, 1])$ let

$$
S_i(y) = n\bigl(y(\xi_i) - y(\xi_{i-1})\bigr), \qquad i = 1, \dots, n, \qquad S = (S_1, \dots, S_n).
$$

Then:

1. the σ-algebra $\sigma(S)$ is sufficient for $\{P_{\mu_\theta, \varepsilon} : \theta \in \Theta\}$;
2. for every $\theta \in \Theta$, under $P_{\mu_\theta, \varepsilon}$ the variables $S_1, \dots, S_n$ are independent and $S_i$ has law $N\bigl(c_i(\theta), n\varepsilon^2\bigr)$.

In particular, for $\varepsilon = \gamma/\sqrt{n}$ with $\gamma > 0$, $S_i$ has law $N\bigl(c_i(\theta), \gamma^2\bigr)$.

The page assumes that the noise level is constant and that the bins are the intervals $[(i-1)/n, i/n)$.

## Depends on

- [Gaussian shift and white noise limit experiments](gaussian-shift-limit-experiment.md)
- [Sufficient sub-σ-algebra](../../sufficient-statistics-and-the-factorization-theo/is-sufficient.md)
- [Gaussian (normal) distribution on the real line](../../../distributions/continuous/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)

## Proof depends on

- [Gaussian shift and white noise limit experiments](gaussian-shift-limit-experiment.md)
- [Itô integral of an elementary integrand](../../../stochastic-calculus/it-integral/ito-integral.md)
- [Factorization implies sufficiency](../../sufficient-statistics-and-the-factorization-theo/is-sufficient-of-with-density.md)
- [Standard real Brownian motion](../../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/is-standard-brownian-motion.md)

## Sources

- L. D. Brown and M. G. Low, "Asymptotic equivalence of nonparametric regression and white noise", *Annals of Statistics* 24(6) (1996), 2384–2398, proof of Theorem 4.1, (4.6) and (4.7), pp. 2390–2391, [DOI:10.1214/aos/1032181159](https://doi.org/10.1214/aos/1032181159).
