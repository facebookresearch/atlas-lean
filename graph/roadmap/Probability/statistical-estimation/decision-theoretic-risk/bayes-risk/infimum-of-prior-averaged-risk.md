# Infimum of prior-averaged risk

Let $\Theta$, $\mathcal X$ and $\mathcal Y$ be the parameter, observation and decision spaces. Fix a loss $\ell:\Theta\times\mathcal Y\to[0,\infty]$, a kernel $P$ from parameters to observations, and a prior measure $\pi$ on $\Theta$, not necessarily a probability measure. Bayes risk is the infimum, over all Markov kernels $\kappa$ from observations to decisions, of the average risk $\int_\Theta \int_{\mathcal Y} \ell(\theta,y)\,(\kappa\circ P)(\theta)(dy)\,\pi(d\theta)$. The composite $(\kappa\circ P)(\theta)$ integrates the decision law at each observation against the observation measure $P(\theta)$. If the decision space is empty and the observation space is nonempty, no Markov decision rule exists and the infimum is $\infty$.

Source: Mathlib, [`ProbabilityTheory.bayesRisk`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Decision/Risk/Defs.lean#L53 "ProbabilityTheory.bayesRisk").
