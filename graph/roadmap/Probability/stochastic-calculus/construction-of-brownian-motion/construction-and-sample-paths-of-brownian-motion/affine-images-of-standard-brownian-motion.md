# Affine images of standard Brownian motion in $\mathbb R^d$

Let $d \ge 1$ and let $\{B(t) : t \ge 0\}$ be a standard
[Brownian motion](brownian-motion-with-drift-and-diffusion-matrix.md) with values in $\mathbb R^d$: a Brownian motion
with drift $0$ and diffusion matrix $I_d$ and with $B(0) = 0$. Let $X$ be an $\mathbb R^d$-valued random variable
on the same probability space, let $\mu \in \mathbb R^d$ and let $\Sigma$ be a real $d \times d$
matrix. Then the process

$$\tilde B(t) = X + \mu t + \Sigma B(t), \qquad t \ge 0,$$

is a Brownian motion with drift $\mu$ and diffusion matrix $\Sigma$, and its initial distribution is the law of $X$.

## Depends on

- [Brownian motion with drift and diffusion matrix](brownian-motion-with-drift-and-diffusion-matrix.md)

## Proof depends on

- [I Indep Fun consequences](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-consequences.md)
- [Linear images of multivariate Gaussians](../../../distributions/continuous/gaussian-and-log-normal-laws/gaussian-conditioning/map-to-euclidean-lin-multivariate-gaussi.md)
- [Translating a multivariate Gaussian](../../../distributions/continuous/gaussian-and-log-normal-laws/gaussian-conditioning/map-add-multivariate-gaussian.md)

## Sources

- P. Mörters and Y. Peres, *Brownian Motion*, Cambridge Series in Statistical and Probabilistic Mathematics 30, Cambridge University Press (2010), Motivation, p. 2, the paragraph after the definition of Brownian motion with drift and diffusion matrix (copy read: the authors' revised manuscript of January 2010, linked from the book's web page; its chapter page ranges agree with the published edition's).
