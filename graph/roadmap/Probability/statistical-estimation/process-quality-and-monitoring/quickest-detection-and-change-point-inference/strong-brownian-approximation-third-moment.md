# Strong Brownian approximation with a third moment

Let $Y_1,Y_2,\ldots$ be independent, identically distributed real random variables with $\mathbb E Y_1=0$, $\mathbb E Y_1^2=1$ and $\mathbb E|Y_1|^3<\infty$. There is a probability space carrying a sequence $(Y_i^*)_{i\ge1}$ with the same joint law as $(Y_i)_{i\ge1}$ and a standard real Brownian motion $W$ such that

$$
\lim_{k\to\infty} k^{-1/3}\left|\sum_{i=1}^k Y_i^*-W(k)\right|=0
\quad\text{almost surely}.
$$

## Expansion

Separate the truncation and blocking estimates, the coupling of block sums to Gaussian increments, and the control of the resulting Brownian clock. The error must hold along the whole sequence on one probability space.

## Depends on

- [Independent random variables](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Equality in distribution on possibly different measure spaces](../../../foundations/identically-distributed-random-variables/equality-in-distribution-on-possibly-different-m.md)
- [Brownian motion with drift and diffusion matrix](../../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/brownian-motion-with-drift-and-diffusion-matrix.md)

## Proof depends on

- [Existence of Brownian motion](../../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [First Borel–Cantelli lemma](../../../foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)

## Sources

- I. Berkes, W. Liu and W. B. Wu, *Komlós–Major–Tusnády approximation under dependence*, Annals of Probability 42 (2014), 794–817, [arXiv:1402.6517v1](https://arxiv.org/abs/1402.6517v1), reprint p. 1, (1.1) with $p=3$; Theorem 2.1, (2.7) and Corollary 2.1(iii), pp. 5–6, for the coupling formulation with independent inputs (the coordinate projection in (1.4)); §3, p. 9, for the proof stages. The arXiv listing records publication in the Annals of Probability (listing read 2026-12-22).
