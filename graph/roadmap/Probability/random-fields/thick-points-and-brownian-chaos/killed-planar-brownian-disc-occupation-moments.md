# Disk occupation moments for killed planar Brownian motion

The occupation time of a disk before planar Brownian motion leaves a larger concentric disk has a logarithmic mean when started outside the smaller disk, and factorial moment bounds uniform in the starting point.

Let $0<r<R$, and let $B$ be standard planar Brownian motion with generator $\tfrac12\Delta$, started at $y\in D(0,R)$. Stop at $\tau_R=\inf\{t\ge 0: |B_t|=R\}$, and put

$$
Z=\int_0^{\tau_R}\mathbf{1}_{\{|B_t|<r\}}\,dt,
\qquad
M=r^2\bigl(\log(R/r)+1/2\bigr).
$$

For $r\le |y|<R$, $\mathbb E_y Z=r^2\log(R/|y|)$. For every starting point $y\in D(0,R)$ and every integer $k\ge1$,

$$
\mathbb E_y[Z^k]\le k!M^k.
$$

In particular, $\mathbb E_y[e^{\lambda Z}]\le(1-\lambda M)^{-1}$ for $0\le\lambda<1/M$. The occupation time is not normalized by the area of the disk.

## Depends on

- [Thick points of planar Brownian occupation time](thick-points-of-planar-brownian-motion.md), for the occupation measure and Brownian convention.

## Proof depends on

- [Multidimensional Brownian motion](../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md).

## Proof sketch

Solve the radial Poisson equation for the mean occupation time with zero boundary value on the outer circle, as in equations (2.4)–(2.5) of the source. Use the Markov property at the ordered integration times in the moment expansion and sum the exponential power series.

## Sources

- A. Dembo, Y. Peres, J. Rosen, and O. Zeitouni, [*Thick points for planar Brownian motion and the Erdős–Taylor conjecture on random walk*](https://doi.org/10.1007/BF02401841), Acta Math. 186 (2001), 239–270, Lemma 2.1, equations (2.1)–(2.5), pp. 243–244.
