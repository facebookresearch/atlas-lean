# $d$-dimensional Brownian motion

Let $d \ge 1$ and $x = (x_1, \dots, x_d) \in \mathbb R^d$. A stochastic process $\{B(t) : t \ge 0\}$ with values in
$\mathbb R^d$, defined on a probability space $(\Omega, \mathcal A, P)$, is a *$d$-dimensional Brownian motion started
in $x$* if

$$B(t) = (B_1(t), \dots, B_d(t))^{\mathsf T}, \qquad t \ge 0,$$

where $B_1, \dots, B_d$ are [independent](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
real processes and each $B_i$ is a linear Brownian motion started in $x_i$:

- $B_i(0) = x_i$;
- $B_i$ has independent increments: for all times $0 \le t_1 \le t_2 \le \dots \le t_n$ the increments
  $B_i(t_n) - B_i(t_{n-1}), \dots, B_i(t_2) - B_i(t_1)$ are independent;
- for all $t \ge 0$ and $h > 0$, $B_i(t + h) - B_i(t)$ is
  [normally distributed](../../../distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)
  with mean $0$ and variance $h$;
- the path $t \mapsto B_i(t)$ is almost surely continuous.

The page assumes that $B_1, \dots, B_d$ are independent in this sense: for all finite sets of times
$T_1, \dots, T_d \subset [0, \infty)$, the random vectors $(B_1(t))_{t \in T_1}, \dots, (B_d(t))_{t \in T_d}$ are
independent.

When $x = 0$, the origin, the process is a *standard* $d$-dimensional Brownian motion.
For $d = 1$ the process is a linear Brownian motion, and for $d = 2$ a planar Brownian motion.

## Depends on

- [Independence of σ-fields, random variables and events](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Gaussian (normal) distribution on the real line](../../../distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)

## Sources

- P. Mörters and Y. Peres, *Brownian Motion*, Cambridge Series in Statistical and Probabilistic Mathematics 30, Cambridge University Press (2010), Definition 2.1 (p. 36), with linear Brownian motion as in Definition 1.1 (p. 7) and independence of processes as defined on p. 37 (copy read: the authors' revised manuscript of January 2010, linked from the book's web page; its chapter page ranges agree with the published edition's).
- R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press (2019), Section 7.1, the paragraph on multidimensional Brownian motion (version read: the author's January 2019 PDF, p. 359).
