# Hammersley-Kingman-Biggins theorem on the speed of branching random walk

The leftmost particle of a supercritical branching random walk moves at a deterministic linear speed given by a Legendre-type transform of the log-Laplace function.

**Theorem (Hammersley–Kingman–Biggins).** In the setting of a supercritical branching random walk on $\mathbb R$ with displacement point process $\mathcal L$ and $\psi(\theta)=\log\mathbb E\sum_{x\in\mathcal L}e^{-\theta x}$, assume $\psi(\theta)<\infty$ for some $\theta>0$. Let $M_n=\min_{|u|=n}V(u)$ be the minimal position in generation $n$ (with $M_n=+\infty$ on extinction). Then, almost surely on the event of survival,

$$\lim_{n\to\infty}\frac{M_n}{n}=\gamma,\qquad\gamma=-\inf_{\theta>0}\frac{\psi(\theta)}{\theta}.$$

Equivalently, in an age-dependent branching process the birth time of the first individual of generation $n$ divided by $n$ converges almost surely to a constant on survival.

## Expansion

Bound E[number of particles in generation n to the left of a n] by the many-to-one formula and Chernoff's inequality, giving the lower bound on M_n / n via Borel-Cantelli. Prove the upper bound by constructing a supercritical embedded Galton-Watson process of particles that travel at speed slightly faster than gamma, using a truncated tilted measure. Show the limit is deterministic by Kingman's subadditive ergodic theorem applied to first-birth times.

## Depends on

- [Extinction probability of a Galton–Watson process](../galton-watson-process/extinction-prob.md)

## Proof depends on

- [Extinction probability of a Galton–Watson process](../galton-watson-process/extinction-prob.md)
- [First Borel–Cantelli lemma for outer measures](../../foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)
- [Biggins' martingale convergence theorem for branching random walk](biggins-martingale-convergence.md)

## Sources

- J. F. C. Kingman, The first birth problem for an age-dependent branching process, Annals of Probability 3 (1975), 790-801, <https://doi.org/10.1214/aop/1176996266>.
- J. M. Hammersley, Postulates for subadditive processes, Annals of Probability 2 (1974), 652-680, <https://doi.org/10.1214/aop/1176996611>.
- J. D. Biggins, The first- and last-birth problems for a multitype age-dependent branching process, Advances in Applied Probability 8 (1976), 446-459, <https://doi.org/10.2307/1426138>.
