# Jeffreys-Lindley paradox

With a point null hypothesis and a continuous alternative prior, data giving a fixed significant z-statistic make the posterior probability of the null tend to one as the sample size grows.

**Theorem (Lindley).** Let $X_1,\dots,X_n$ be i.i.d. $N(\theta,\sigma^2)$ with $\sigma>0$ known, let $H_0:\theta=\theta_0$ have prior probability $p_0\in(0,1)$, and under $H_1$ let $\theta$ have a prior density $g$ that is continuous and positive at $\theta_0$. Fix $z\in\mathbb{R}$ and consider samples with $\sqrt n(\bar X_n-\theta_0)/\sigma=z$. Then the Bayes factor of $H_0$ against $H_1$ satisfies

$$
B_{01}=\frac{\sqrt n\,e^{-z^2/2}}{\sigma\sqrt{2\pi}\,g(\theta_0)}\,(1+o(1))\qquad(n\to\infty),
$$

so $P(H_0\mid X_1,\dots,X_n)=\bigl(1+\frac{1-p_0}{p_0}B_{01}^{-1}\bigr)^{-1}\to1$, even though for $|z|$ above the two-sided critical value the classical test rejects $H_0$ at that level for every $n$.

The paradox is a conflict between fixed-level testing and Bayes factors for sharp nulls: for fixed $z$ the evidence against $H_0$ measured by $p$-values stays constant while the alternative spreads its mass over a region of width of order one.

## Expansion

Reduce to the sufficient statistic $\bar X_n\sim N(\theta,\sigma^2/n)$. Compute $m_0=\sqrt{n/(2\pi\sigma^2)}\,e^{-z^2/2}$ and show $m_1=\int\sqrt{n/(2\pi\sigma^2)}\exp(-n(\bar x-\theta)^2/2\sigma^2)g(\theta)d\theta\to g(\theta_0)$ by continuity of $g$ and the approximate-identity property of the normal kernel, using $\bar x\to\theta_0$. Combine into the Bayes factor and posterior odds.

## Depends on

- [Normal–Normal conjugacy with known variance](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/conjugate-priors/posterior-gaussian-likelihood-gaussian-r.md)

## Proof depends on

- [Normal–Normal conjugacy with known variance](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/conjugate-priors/posterior-gaussian-likelihood-gaussian-r.md)

## Sources

- D. V. Lindley, *A statistical paradox*, Biometrika 44(1–2) (1957), 187–192, <https://doi.org/10.1093/biomet/44.1-2.187>.
