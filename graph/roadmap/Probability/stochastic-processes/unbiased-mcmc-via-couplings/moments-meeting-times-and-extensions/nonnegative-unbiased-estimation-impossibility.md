# Impossibility of general nonnegative unbiased estimation

No general algorithm transforms arbitrary real-valued i.i.d. unbiased estimators of $\lambda$ into a nonnegative unbiased estimator of any nonconstant $f(\lambda)$, and lower-bounded estimators permit only nondecreasing targets, ruling out $1/\lambda$ without upper bounds.

Let $\mathcal{X} \subseteq \mathbb{R}$ be a known support domain, let $\mathcal{M}_1(\mathcal{X})$ be the class of all integrable probability distributions supported on $\mathcal{X}$, and let $f : I \to [0, \infty)$ be a target function on the set of means $I$ of $\mathcal{M}_1(\mathcal{X})$. An **$f$-factory** over $\mathcal{X}$ is a randomized measurable scheme $(\varphi, T)$ taking an i.i.d. sequence $(X_n)_{n \ge 1}$ with law $\mu \in \mathcal{M}_1(\mathcal{X})$ and mean $\lambda = \mathbb{E}_\mu[X_1]$ (stopping at an a.s. finite stopping time $T$) that, for every $\mu \in \mathcal{M}_1(\mathcal{X})$, outputs a nonnegative random variable $\varphi(U, X_1, \dots, X_T) \ge 0$ with exact expectation $f(\lambda)$.

1. (Unbounded real-valued estimators, Theorem 2.1 and Lemma 2.1) If $\mathcal{X} = \mathbb{R}$, no $f$-factory exists for any nonconstant function $f : \mathbb{R} \to [0, \infty)$ (Lemma 2.1: for any known $\eta \ge 0$, no $\mathbb{R}$-algorithm turns i.i.d. inputs from every law with mean $\lambda > \eta$ into a nonnegative unbiased estimator of $\lambda$ itself).
2. (Half-bounded estimators, Lemma 3.1) If $\mathcal{X} = [a, \infty)$ ($a \in \mathbb{R}$), an $f$-factory exists only if $f$ is nondecreasing on $[a, \infty)$; symmetrically, if $\mathcal{X} = (-\infty, b]$, a $g$-factory exists only if $g$ is nonincreasing. In particular, no nonnegative unbiased estimator of $f(\lambda) = 1/\lambda$ exists for general nonnegative unbiased inputs on $(0, \infty)$ without a known upper bound on the inputs.

## Depends on

- [Glynn–Rhee randomized telescoping estimator](../glynn-rhee-and-coupled-telescoping/glynn-rhee-randomized-telescoping-estimator.md)

## Proof depends on

- [Monte Carlo estimator is unbiased](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/monte-carlo-and-importance-sampling/integral-mc-estimate.md)

## Sources

- P. E. Jacob and A. H. Thiery, *On nonnegative unbiased estimators*, Annals of Statistics 43(2) (2015), 769–784, Theorem 2.1, Lemma 2.1, and Lemma 3.1, [DOI:10.1214/15-AOS1311](https://doi.org/10.1214/15-AOS1311), [arXiv:1309.6473](https://arxiv.org/abs/1309.6473).
