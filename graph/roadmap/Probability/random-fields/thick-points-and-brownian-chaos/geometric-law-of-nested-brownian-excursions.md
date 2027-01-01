# The geometric law of nested Brownian excursions

Starting on a middle circle, the number of trips to a smaller circle before reaching an outer circle is geometric on the nonnegative integers. The parameter is determined by the logarithms of the three radii.

Let $0<r<R<L$, fix a center $x\in\mathbb R^2$, and start standard planar Brownian motion on $\partial D(x,R)$. Stop at the first hit of $\partial D(x,L)$. Count one trip each time the path reaches $\partial D(x,r)$ after starting at, or returning to, $\partial D(x,R)$, before the stop. Write $N$ for the resulting count. Put

$$
p=\frac{\log(L/R)}{\log(L/r)}\in(0,1).
$$

The probability of hitting the inner circle before the outer circle on the first trial is $p$. For every integer $j\ge0$,

$$
\mathbb P(N=j)=(1-p)p^j,\qquad \mathbb P(N\ge j)=p^j.
$$

The count starts at zero, and each counted trip must reach the inner circle; unfinished trials at the outer stopping circle do not count.

## Depends on

- [Multidimensional Brownian motion](../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md).

## Proof depends on

- [Multidimensional Brownian motion](../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md).

## Proof sketch

Use the radial harmonic function $u(y)=\log|y-x|$ on the annulus and its values on the two boundary circles. The strong Markov property at each return to the middle circle gives the same trial probability. In the nested scale process a visit from the next larger circle generates a geometric number of smaller-circle visits, as in equations (7.3)–(7.5).

## Sources

- A. Dembo, Y. Peres, J. Rosen, and O. Zeitouni, [*Thick points for planar Brownian motion and the Erdős–Taylor conjecture on random walk*](https://doi.org/10.1007/BF02401841), Acta Math. 186 (2001), 239–270, Section 7, pp. 260–261, equations (7.3)–(7.5).
