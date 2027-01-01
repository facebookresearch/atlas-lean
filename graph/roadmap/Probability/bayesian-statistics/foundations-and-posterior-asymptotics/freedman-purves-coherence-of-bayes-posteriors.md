# Freedman-Purves theorem: coherent inferences are Bayes posteriors

On finite parameter and sample spaces, a rule that posts conditional odds after each observation cannot be exploited by a bookie exactly when it is the posterior of some prior.

**Theorem (Freedman–Purves).** Let $\Theta$ and $\mathcal{X}$ be finite sets and let $(P_\theta)_{\theta\in\Theta}$ be probability vectors on $\mathcal{X}$. An inference is a family $(Q(\cdot\mid x))_{x\in\mathcal{X}}$ of probability vectors on $\Theta$. A bookie's strategy is a family of functions $b_x:\Theta\to\mathbb{R}$, $x\in\mathcal{X}$; after observing $x$ the bettor pays $\sum_{\theta}b_x(\theta)Q(\theta\mid x)$ and receives $b_x(\theta)$, so that the bookie's expected gain under $\theta$ is

$$
g(\theta)=\sum_{x\in\mathcal{X}}P_\theta(x)\Bigl(\sum_{\theta'}b_x(\theta')Q(\theta'\mid x)-b_x(\theta)\Bigr).
$$

There is no strategy with $g(\theta)>0$ for every $\theta\in\Theta$ if and only if there is a probability vector $\pi$ on $\Theta$ such that, for every $x$ with $m_\pi(x)=\sum_\theta\pi(\theta)P_\theta(x)>0$,

$$
Q(\theta\mid x)=\frac{\pi(\theta)P_\theta(x)}{m_\pi(x)}\qquad(\theta\in\Theta).
$$

For observations $x$ with $m_\pi(x)=0$ the inference is unconstrained, since such $x$ never occur under any $\theta$ charged by $\pi$; the denominator in the display is positive whenever the formula is required.

## Expansion

State the finite posterior and its normalizer, and the bookie's gain, which is linear in the strategy and, after averaging, bilinear in the strategy and the prior. Show that a Bayes posterior gives $\sum_\theta\pi(\theta)g(\theta)=0$ for every strategy, so no strategy wins uniformly. For the converse, apply a minimax or separating-hyperplane argument to the convex cone of gain vectors to obtain $\pi$ with $\sum_\theta\pi(\theta)g(\theta)\le0$ for all strategies, and deduce the posterior formula on observations of positive marginal mass.

## Depends on

- [Bayes posterior](../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/bayes-rule/bayes-posterior.md)

## Proof depends on

- [Bayes posterior](../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/bayes-rule/bayes-posterior.md)

## Sources

- D. A. Freedman and R. A. Purves, *Bayes' method for bookies*, Annals of Mathematical Statistics 40(4) (1969), 1177–1186, main theorem, <https://doi.org/10.1214/aoms/1177697494>.
