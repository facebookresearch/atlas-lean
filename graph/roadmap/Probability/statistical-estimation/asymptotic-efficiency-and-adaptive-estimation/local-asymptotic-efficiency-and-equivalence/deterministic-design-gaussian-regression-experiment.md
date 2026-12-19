# Deterministic-design Gaussian nonparametric regression experiment

The deterministic-design Gaussian nonparametric regression experiment observes $Y_{ni} = f(x_{ni}) + \sigma(x_{ni})\,\varepsilon_{ni}$, $i = 1, \dots, n$, at known design points $x_{n1}, \dots, x_{nn}$, with independent standard normal errors $\varepsilon_{ni}$, a known function $\sigma$, and an unknown regression function $f$ in a parameter set $\Theta$.

Let $I \subseteq \mathbb{R}$ be an interval, let $n \ge 1$ be an integer, let $x_{n1}, \dots, x_{nn} \in I$ be known design points, let $\sigma : I \to (0, \infty)$ be a known measurable function, and let $\Theta$ be a nonempty set of measurable functions $f : I \to \mathbb{R}$. For $f \in \Theta$, let $P_{n,f}$ be the joint law on $\mathbb{R}^n$ of

$$
Y_{ni} = f(x_{ni}) + \sigma(x_{ni})\,\varepsilon_{ni}, \qquad i = 1, \dots, n,
$$

where $\varepsilon_{n1}, \dots, \varepsilon_{nn}$ are independent random variables with law $N(0, 1)$. The *deterministic-design Gaussian nonparametric regression experiment* is

$$
\mathcal{E}_n = \bigl(\mathbb{R}^n, \mathcal{B}(\mathbb{R}^n), \{P_{n,f} : f \in \Theta\}\bigr).
$$

Brown and Low's deterministic scheme takes $x_{ni} = H^{-1}\bigl(i/(n+1)\bigr)$ for a known increasing c.d.f. $H$.

## Depends on

- [Statistical experiment and dominated experiment](../../minimax-lower-bounds/comparison-of-statistical-experiments/statistical-experiments-and-decision-risk/statistical-experiment.md)
- [Gaussian (normal) distribution on the real line](../../../distributions/continuous/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)

## Proof depends on

None.

## Sources

- L. D. Brown and M. G. Low, "Asymptotic equivalence of nonparametric regression and white noise", *Annals of Statistics* 24(6) (1996), 2384–2398, Section 1, (1.1) and (1.3), pp. 2385–2386, [DOI:10.1214/aos/1032181159](https://doi.org/10.1214/aos/1032181159).
