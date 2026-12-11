# Occupation at centers with prescribed Brownian excursion counts

Brownian motion has thickness close to $a$ at any center whose excursion counts stay in the prescribed bands, uniformly down to the last scale at which the counts are constrained.

Take $0<a<2$, $\varepsilon_1=1/8$, $S=[\varepsilon_1,2\varepsilon_1]^2$, and

$$
\varepsilon_k=\frac{\varepsilon_1}{(k!)^3},
\qquad
n_k=3ak^2\log k.
$$

Let $B$ be standard planar Brownian motion from $0$. For $x\in S$ and $\rho\in\{1/2,2\}$, let $N_k^x(\rho)$ count the completed excursions from $\partial D(x,\varepsilon_{k-1})$ to $\partial D(x,\varepsilon_k)$ before the first hit of $\partial D(x,\rho)$. A center is *$m$-perfect* if, for all $2\le k\le m$,

$$
n_k-k\le N_k^x(1/2)\le N_k^x(2)\le n_k+k.
$$

Let $\theta$ be the first hit of the unit circle. Almost surely there is an error $\delta(r)\ge0$ with $\delta(r)\to0$ as $r\downarrow0$ such that for all $m\ge2$, all $m$-perfect $x\in S$, and all sufficiently small $r\ge\varepsilon_m$,

$$
\left|\frac{\mu_\theta(D(x,r))}{r^2(\log(1/r))^2}-a\right|\le\delta(r).
$$

The error and the small-radius range are uniform in $x$ and $m$. The conclusion is not restricted to the radii $\varepsilon_k$.

## Depends on

- [Thick points of planar Brownian occupation time](thick-points-of-planar-brownian-motion.md).

## Proof depends on

- [Disk occupation moments for killed planar Brownian motion](killed-planar-brownian-disc-occupation-moments.md).
- [First Borel–Cantelli lemma](../../foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md).

## Proof sketch

The two concentric stopping disks bracket the unit-disk exit. Lemmas 6.1 and 6.3 give the lower and upper occupation bounds from the count bands; Lemmas 6.2 and 6.4 supply the estimates used in their proofs. Disk inclusions and radius comparisons extend the bounds to the radii between count scales.

## Sources

- A. Dembo, Y. Peres, J. Rosen, and O. Zeitouni, [*Thick points for planar Brownian motion and the Erdős–Taylor conjecture on random walk*](https://doi.org/10.1007/BF02401841), Acta Math. 186 (2001), 239–270, Section 3, equation (3.3) and Lemma 3.1, equation (3.7), and Section 6, Lemmas 6.1–6.4.
