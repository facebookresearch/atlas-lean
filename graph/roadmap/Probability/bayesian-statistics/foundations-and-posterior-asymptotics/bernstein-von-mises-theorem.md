# Bernstein-von Mises theorem for regular parametric models

In a regular parametric model with a prior that is continuous and positive at the truth, the posterior is close in total variation to a normal law centred at an efficient estimator with covariance given by the inverse Fisher information.

**Theorem (Bernstein–von Mises).** Let $\Theta\subseteq\mathbb{R}^k$ be open and let $(P_\theta)_{\theta\in\Theta}$ be differentiable in quadratic mean at $\theta_0\in\Theta$ with score $\dot\ell_{\theta_0}$ and nonsingular Fisher information $I_{\theta_0}$. Suppose that for every $\varepsilon>0$ there is a sequence of tests $\phi_n$ with

$$
P_{\theta_0}^n\phi_n\to0,\qquad \sup_{\|\theta-\theta_0\|\ge\varepsilon}P_\theta^n(1-\phi_n)\to0,
$$

and that the prior has a Lebesgue density that is continuous and positive in a neighbourhood of $\theta_0$. Let $\Delta_{n}=n^{-1/2}\sum_{i=1}^nI_{\theta_0}^{-1}\dot\ell_{\theta_0}(X_i)$ for $X_1,\dots,X_n$ i.i.d. $P_{\theta_0}$. Then

$$
\Bigl\|\Pi(\cdot\mid X_1,\dots,X_n)-N\bigl(\theta_0+n^{-1/2}\Delta_{n},\ (nI_{\theta_0})^{-1}\bigr)\Bigr\|_{TV}\to0\quad\text{in }P_{\theta_0}^n\text{-probability}.
$$

Any efficient estimator $\hat\theta_n$ may replace $\theta_0+n^{-1/2}\Delta_n$. Total-variation closeness alone does not make every credible set a confidence set (removing a single point does not change posterior mass but can destroy coverage). For the specific credible ellipsoids $C_n=\{\theta:n(\theta-\hat\theta_n)^\top I_{\theta_0}(\theta-\hat\theta_n)\le\chi^2_{k,1-\gamma}\}$, whose posterior mass tends to $1-\gamma$ by the theorem, one also has $P_{\theta_0}^n(\theta_0\in C_n)\to1-\gamma$ because $\sqrt n(\hat\theta_n-\theta_0)\Rightarrow N(0,I_{\theta_0}^{-1})$.

## Expansion

Introduce differentiability in quadratic mean and the local asymptotic normality expansion of the log-likelihood ratio in the local parameter $h=\sqrt n(\theta-\theta_0)$. Prove that the posterior of $h$ concentrates on balls of radius $M_n\to\infty$ slowly, using the tests and the prior positivity. Use the integrated LAN approximation on bounded local sets to compare the normalized posterior density of $h$ in $L^1$ with the normal density proportional to $\exp(h^\top I\Delta_n-h^\top Ih/2)$. Control the tails by concentration to conclude in total variation.

## Depends on

- [Bayes posterior](../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/bayes-rule/bayes-posterior.md)

## Proof depends on

- [Bayes posterior](../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/bayes-rule/bayes-posterior.md)
- [Bernstein–von Mises for the Beta–Binomial allele-frequency posterior](../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/bayes-rule/beta-binomial-posterior-normal-limit.md)

## Sources

- A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press (1998), Theorem 10.1, <https://doi.org/10.1017/CBO9780511802256>.
- L. Le Cam and G. L. Yang, *Asymptotics in Statistics: Some Basic Concepts*, 2nd edition, Springer (2000), Chapter 8, <https://doi.org/10.1007/978-1-4612-1166-2>.
