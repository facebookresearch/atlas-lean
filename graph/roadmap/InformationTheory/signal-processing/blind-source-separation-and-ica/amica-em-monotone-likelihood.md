# Expectation–maximization updates and monotone likelihood for AMICA

Alternating exact posterior responsibility E-steps over AMICA model and Gaussian subcomponent labels with closed-form source-mixture M-steps and a Q-increasing demixing update monotonically increases the observed-data log-likelihood.

**Theorem (Dempster–Laird–Rubin 1977, Theorem 1, for the EM algorithm of Palmer–Makeig–Kreutz-Delgado–Rao 2008, Section 4).** Given $N \ge 1$ i.i.d. observations $x_1, \dots, x_N \in \mathbb{R}^d$ under the Gaussian-mixture AMICA model with parameter tuple $\Theta$ (all $\gamma_h, \alpha_{hij}, \sigma_{hij}^2 > 0$ and $W^{(h)} \in \mathrm{GL}(d, \mathbb{R})$), let $\ell(\Theta) = \sum_{t=1}^N \log p_X(x_t; \Theta)$ be the observed-data log-likelihood. In the E-step at $\Theta^{(k)}$, compute model responsibilities $v_{th} = \mathbb{P}(H_t = h \mid x_t; \Theta^{(k)})$ and component responsibilities $u_{thij} = v_{th}\,\mathbb{P}(J_{ti} = j \mid H_t = h, x_t; \Theta^{(k)})$, forming the complete-data auxiliary objective $Q(\Theta \mid \Theta^{(k)})$. In the M-step, update $\gamma_h$, $\alpha_{hij}$, $\mu_{hij}$, and $\sigma_{hij}^2$ to their unique closed-form responsibility-weighted maximizers of $Q$ (assuming $\sum_t u_{thij} > 0$ and non-collinear residuals keeping $\sigma_{hij}^2 > 0$), and update $(W^{(h)}, c^{(h)})$ by any generalized-EM ascent step satisfying $Q(\Theta^{(k+1)} \mid \Theta^{(k)}) \ge Q(\Theta^{(k)} \mid \Theta^{(k)})$. Then every iteration satisfies $\ell(\Theta^{(k+1)}) \ge \ell(\Theta^{(k)})$ (a special case of Dempster–Laird–Rubin's Theorem 1, which needs only Q-improvement).

## Depends on

- [Gaussian-mixture AMICA model](amica-mixture-of-gaussians-model.md)
- [The EM objective](../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/expectation-maximization-algorithm/em-q.md)

## Proof depends on

- [Gaussian-mixture AMICA model](amica-mixture-of-gaussians-model.md)
- [The EM objective](../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/expectation-maximization-algorithm/em-q.md)
- [EM iterates have monotone likelihood](../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/expectation-maximization-algorithm/log-lik-iterate-monotone.md)

## Expansion

Split into four lemmas: (1) complete-data factorization of the joint density over $(H_t, J_{t1}, \dots, J_{td})$ and exact E-step responsibility formulas $v_{th}, u_{thij}$; (2) closed-form M-step optimality for $\gamma_h$, $\alpha_{hij}$, $\mu_{hij}$, and $\sigma_{hij}^2$ via Jensen's inequality and weighted least squares; (3) positive-definiteness of the diagonal-block Newton Hessian approximation for $W^{(h)}$ ensuring a line-searched ascent step increases $Q$; (4) invocation of the general EM monotone-likelihood theorem to deduce $\ell(\Theta^{(k+1)}) \ge \ell(\Theta^{(k)})$.

## Sources

- J. A. Palmer, S. Makeig, K. Kreutz-Delgado and B. D. Rao, "Newton method for the ICA mixture model", *Proceedings of the IEEE ICASSP*, 2008, 1805–1808, Section 4 (its EM parameter updates; the section states no monotonicity theorem), [doi:10.1109/ICASSP.2008.4517982](https://doi.org/10.1109/ICASSP.2008.4517982).
- A. P. Dempster, N. M. Laird and D. B. Rubin, "Maximum likelihood from incomplete data via the EM algorithm", *Journal of the Royal Statistical Society, Series B* 39(1) (1977), 1–38, Theorem 1, [doi:10.1111/j.2517-6161.1977.tb01600.x](https://doi.org/10.1111/j.2517-6161.1977.tb01600.x).
