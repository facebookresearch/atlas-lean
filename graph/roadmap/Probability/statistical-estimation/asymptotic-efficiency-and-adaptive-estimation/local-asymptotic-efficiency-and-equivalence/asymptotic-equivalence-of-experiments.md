# Asymptotic equivalence of sequences of experiments

Two sequences of statistical experiments with a common parameter set are asymptotically equivalent when the Le Cam distance between their $n$-th terms tends to zero.

Let $\Theta$ be a nonempty set and, for each integer $n \ge 1$, let $\mathcal{E}_n$ and $\mathcal{F}_n$ be statistical experiments with parameter set $\Theta$, on sample spaces that may differ from each other and may depend on $n$. The sequences $(\mathcal{E}_n)_{n \ge 1}$ and $(\mathcal{F}_n)_{n \ge 1}$ are *asymptotically equivalent* if

$$
\lim_{n \to \infty} \Delta(\mathcal{E}_n, \mathcal{F}_n) = 0,
$$

where $\Delta$ is the Le Cam distance.

## Depends on

- [Statistical experiment and dominated experiment](../../minimax-lower-bounds/comparison-of-statistical-experiments/statistical-experiments-and-decision-risk/statistical-experiment.md)
- [Le Cam pseudometric and experiment types](../../minimax-lower-bounds/comparison-of-statistical-experiments/le-cam-deficiency-and-torgersen-comparison/le-cam-pseudometric.md)

## Proof depends on

None.

## Sources

- M. Nussbaum, "Asymptotic equivalence of density estimation and Gaussian white noise", *Annals of Statistics* 24(6) (1996), 2399–2430, Section 1, p. 2400, and Section 9, (68), pp. 2425–2426, [DOI:10.1214/aos/1032181160](https://doi.org/10.1214/aos/1032181160).
- L. D. Brown and M. G. Low, "Asymptotic equivalence of nonparametric regression and white noise", *Annals of Statistics* 24(6) (1996), 2384–2398, Section 3, p. 2388, [DOI:10.1214/aos/1032181159](https://doi.org/10.1214/aos/1032181159).
