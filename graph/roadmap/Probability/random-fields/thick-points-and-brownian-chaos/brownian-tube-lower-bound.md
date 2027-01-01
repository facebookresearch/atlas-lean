# Brownian motion in a tube around a line

Let $(W_t)_{t\ge 0}$ be standard real Brownian motion started at zero. For every real $\mu>0$ there is a constant $c>0$ independent of the time horizon $T$ such that for every real $T\ge 1$,

$$
\mathbb P\!\left(\max_{0\le t\le T}|W_t-\mu t|\le\sqrt T\right)
\ge c\exp\!\left(\frac{\mu\sqrt T-\mu^2 T}{2}\right).
$$

## Depends on

- [Existence of Brownian motion](../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)

## Proof depends on

- [Girsanov's theorem for a constant drift](../../stochastic-calculus/has-law-sub-drift-with-density.md)

## Expansion

Pass from the finite-dimensional change of law to the path event by continuity. Supply Brownian scaling and the positive probability of staying in $[-1,1]$ until time one and ending at or above $1/2$.

## Sources

- X. Hu, J. Miller and Y. Peres, *Thick points of the Gaussian free field*, Ann. Probab. 38 (2010), [arXiv:0902.3842v3](https://arxiv.org/abs/0902.3842v3), Appendix A, Lemma A.3 and proof, p. 28.
