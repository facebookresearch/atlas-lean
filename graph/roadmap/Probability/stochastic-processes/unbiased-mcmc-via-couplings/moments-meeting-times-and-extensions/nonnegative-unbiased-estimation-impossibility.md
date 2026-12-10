# Jacob–Thiery impossibility of universal nonnegative unbiased estimators

No general algorithm transforms arbitrary real-valued i.i.d. unbiased estimators of $\lambda$ into a nonnegative unbiased estimator of any nonconstant $f(\lambda)$, and lower-bounded estimators permit only nondecreasing targets, ruling out $1/\lambda$ without upper bounds.

Let $\mathcal{X} \subseteq \mathbb{R}$ be a known support domain, let $\mathcal{M}_1(\mathcal{X})$ be the class of all integrable probability distributions supported on $\mathcal{X}$, and let $f : I \to [0, \infty)$ be a target function on the set of means $I$ of $\mathcal{M}_1(\mathcal{X})$. An **$f$-factory** over $\mathcal{X}$ is a randomized measurable scheme $(\varphi, T)$ taking an i.i.d. sequence $(X_n)_{n \ge 1}$ with law $\mu \in \mathcal{M}_1(\mathcal{X})$ and mean $\lambda = \mathbb{E}_\mu[X_1]$ (stopping at an a.s. finite stopping time $T$) that outputs a nonnegative random variable $\varphi(U, X_1, \dots, X_T) \ge 0$ with exact expectation $f(\lambda)$.

1. (Unbounded real-valued estimators, Theorem 2.1) If $\mathcal{X} = \mathbb{R}$, no $f$-factory exists for any nonconstant function $f : \mathbb{R} \to [0, \infty)$ (even if $\lambda$ is known to exceed a given lower bound $\eta \ge 0$, Lemma 2.1).
2. (Half-bounded estimators, Lemma 3.1) If $\mathcal{X} = [a, \infty)$ ($a \in \mathbb{R}$), an $f$-factory exists only if $f$ is nondecreasing on $[a, \infty)$; symmetrically, if $\mathcal{X} = (-\infty, b]$, a $g$-factory exists only if $g$ is nonincreasing. In particular, no nonnegative unbiased estimator of $f(\lambda) = 1/\lambda$ exists for general nonnegative unbiased inputs on $(0, \infty)$ without a known upper bound on the inputs.

## Proof sketch

For part 1 (and part 2), suppose $f(\lambda_X) > f(\lambda_Y)$ with $\lambda_X \ne \lambda_Y$ (for $\mathcal{X} = [a, \infty)$, take $a \le \lambda_X < \lambda_Y$). Given a law $\mu_X$ with mean $\lambda_X$, construct a perturbed mixture law $\mu_Y = (1 - \varepsilon)\mu_X + \varepsilon \delta_c$ with mean $\lambda_Y$ (choosing $c = \lambda_X + (\lambda_Y - \lambda_X)/\varepsilon \in \mathcal{X}$). Because the algorithm terminates in finite time $T$ almost surely under $\mu_X$, for small $\varepsilon > 0$ the trajectory $(Y_1, \dots, Y_T)$ agrees with $(X_1, \dots, X_T)$ with probability $(1 - \varepsilon)^T \to 1$; by nonnegativity and Fatou's lemma, $f(\lambda_Y) = \mathbb{E}_{\mu_Y}[\varphi] \ge \liminf_{\varepsilon \downarrow 0} \mathbb{E}_{\mu_X}[(1 - \varepsilon)^T \varphi] = f(\lambda_X)$, a contradiction.

## Depends on

- [Glynn–Rhee randomized telescoping estimator](../glynn-rhee-and-coupled-telescoping/glynn-rhee-randomized-telescoping-estimator.md)
- [The Monte Carlo estimator is unbiased](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/monte-carlo-and-importance-sampling/integral-mc-estimate.md)

## Proof depends on

- [The Monte Carlo estimator is unbiased](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/monte-carlo-and-importance-sampling/integral-mc-estimate.md)

## Sources

- P. E. Jacob and A. H. Thiery, *On nonnegative unbiased estimators*, Annals of Statistics 43(2) (2015), 769–784, Theorem 2.1, Lemma 2.1, and Lemma 3.1, [DOI:10.1214/15-AOS1311](https://doi.org/10.1214/15-AOS1311).
