# Gaussian shift and white noise limit experiments

The finite-dimensional Gaussian shift experiment $\mathcal{G}_I = \{N_d(h, I^{-1}) : h \in \mathbb{R}^d\}$ and the Gaussian white noise experiment $dY_t = f(t)\,dt + \varepsilon\,dW_t$ on $[0, 1]$ serve as the canonical limit experiments for parametric LAN models and nonparametric function estimation.

1. *Finite-dimensional Gaussian shift experiment:* For $d \ge 1$ and a symmetric positive definite information matrix $I \in \mathbb{R}^{d \times d}$ ($I \succ 0$), the *Gaussian shift experiment* $\mathcal{G}_I$ is

$$
\mathcal{G}_I = \bigl(\mathbb{R}^d,\; \mathcal{B}(\mathbb{R}^d),\; \{N_d(h, I^{-1}) : h \in \mathbb{R}^d\}\bigr).
$$

Equivalently (via the invertible sufficient transformation $Y = I X$), $\mathcal{G}_I$ is statistically equivalent to $\{N_d(I h, I) : h \in \mathbb{R}^d\}$, with log-likelihood ratio $\log \frac{dN_d(h, I^{-1})}{dN_d(0, I^{-1})}(X) = h^\top (I X) - \frac{1}{2} h^\top I h$.

2. *Gaussian white noise experiment:* For a noise level $\varepsilon > 0$ and a nonempty parameter class $\mathcal{F} \subseteq L^2([0, 1])$, the *Gaussian white noise experiment* $\mathcal{W}_\varepsilon(\mathcal{F})$ on the continuous path space $(C([0, 1]), \mathcal{B}(C([0, 1])))$ consists of the probability laws $\{P_{f, \varepsilon} : f \in \mathcal{F}\}$ of the shifted scaled Brownian motion

$$
Y_t = \int_0^t f(s)\,ds + \varepsilon W_t \qquad (t \in [0, 1]),
$$

where $(W_t)_{t \in [0, 1]}$ is a standard Brownian motion on $[0, 1]$. By the Cameron–Martin theorem, $P_{f, \varepsilon} \ll P_{0, \varepsilon}$ for every $f \in L^2([0, 1])$ with Radon–Nikodym derivative

$$
\frac{dP_{f, \varepsilon}}{dP_{0, \varepsilon}}(Y) = \exp\!\left(\frac{1}{\varepsilon^2} \int_0^1 f(t)\,dY_t - \frac{1}{2\varepsilon^2} \int_0^1 f(t)^2\,dt\right).
$$

## Depends on

- [Statistical experiment and dominated experiment](../../../minimax-lower-bounds/comparison-of-statistical-experiments/statistical-experiments-and-decision-risk/statistical-experiment.md)
- [The multivariate Gaussian density](../../../../distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/multivariate-gaussian-eq-with-density.md)
- [Brownian adapter](../../../../central-limit-theorems/exists-measurable-brownian-path-gaussian.md)
- [Girsanov's theorem for a constant drift](../../../../stochastic-calculus/has-law-sub-drift-with-density.md)

## Proof depends on

None.

## Sources

- L. Le Cam, *Asymptotic Methods in Statistical Decision Theory*, Springer, 1986, Chapter 9, [DOI:10.1007/978-1-4612-4946-7](https://doi.org/10.1007/978-1-4612-4946-7).
- A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Section 9.2, [DOI:10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256).
- L. D. Brown and M. G. Low, "Asymptotic equivalence of nonparametric regression and white noise", *Annals of Statistics* 24(6) (1996), 2384–2398, Section 1, [DOI:10.1214/aos/1032181159](https://doi.org/10.1214/aos/1032181159).
