# Hammersley-Kingman-Biggins theorem on the speed of branching random walk

The leftmost particle of a supercritical branching random walk moves at a deterministic linear speed given by a Legendre-type transform of the log-Laplace function.

**Theorem (Hammersley–Kingman–Biggins).** In the setting of a supercritical branching random walk on $\mathbb R$ with displacement point process $\mathcal L$ and $\psi(\theta)=\log\mathbb E\sum_{x\in\mathcal L}e^{-\theta x}$, assume $\psi(\theta)<\infty$ for some $\theta>0$. Let $M_n=\min_{|u|=n}V(u)$ be the minimal position in generation $n$ (with $M_n=+\infty$ on extinction). Then, almost surely on the event of survival,

$$\lim_{n\to\infty}\frac{M_n}{n}=\gamma,\qquad\gamma=-\inf_{\theta>0}\frac{\psi(\theta)}{\theta}.$$

Equivalently, in an age-dependent branching process the birth time of the first individual of generation $n$ divided by $n$ converges almost surely to a constant on survival.

## Expansion

Bound E[number of particles in generation n to the left of a n] by the many-to-one formula and Chernoff's inequality, giving the lower bound on M_n / n via Borel-Cantelli. Prove the upper bound by constructing a supercritical embedded Galton-Watson process of particles that travel at speed slightly faster than gamma, using a truncated tilted measure. Show the limit is deterministic by Kingman's subadditive ergodic theorem applied to first-birth times.

- Show that, almost surely on survival of the original walk, some particle starts a surviving copy of the embedded process.
- Control the positions along a surviving line of descent between successive block generations.

## Depends on

- [Branching random walk and log-Laplace function before the boundary-case normalization](../../high-dimensional-probability/random-matrices/wigner-s-semicircle-law/log-correlated-characteristic-polynomials/branching-random-walk-and-derivative-martingale.md)
- [Extinction probability of a Galton–Watson process](../galton-watson-process/extinction-prob.md)

## Proof depends on

- [Extinction probability of a Galton–Watson process](../galton-watson-process/extinction-prob.md)
- [Chernoff bound for the empirical mean](../../large-deviations/cram-r-s-theorem/measure-empirical-mean-le-of-threshold.md) for the left tail under the normalized truncated displacement intensity.
- [Monotone convergence](../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md) for particle counts as the displacement cutoff increases.
- [Markov's inequality](../../stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md) at threshold one for the number of particles at or below $an$ when $a<\gamma$.
- [First Borel–Cantelli lemma for outer measures](../../foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)
- [Biggins' martingale convergence theorem for branching random walk](biggins-martingale-convergence-theorem.md)
- [Cramér lower bound on small balls at gradient points](../../large-deviations/cram-r-s-theorem/cramer-lower-bound-ball.md) for the mean displacement over a block under the normalized truncated intensity.
- [Galton–Watson extinction criterion](../galton-watson-process/extinction-prob-eq-one-iff.md) for positive survival probability of the supercritical embedded process.
- [Lévy's upward theorem](../../martingales/levy-s-upward-theorem/levy-upward-theorem.md) for the conditional probability that some particle starts a surviving copy.

## Sources

- J. F. C. Kingman, The first birth problem for an age-dependent branching process, Annals of Probability 3 (1975), 790-801, <https://doi.org/10.1214/aop/1176996266>.
- J. M. Hammersley, Postulates for subadditive processes, Annals of Probability 2 (1974), 652-680, <https://doi.org/10.1214/aop/1176996611>.
- J. D. Biggins, The first- and last-birth problems for a multitype age-dependent branching process, Advances in Applied Probability 8 (1976), 446-459, <https://doi.org/10.2307/1426138>.
