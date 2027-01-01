# A square-integrable Poisson equation implies a stationary Markov chain CLT

Let $(X_i)_{i\ge 0}$ be a stationary Markov chain on a measurable space $(\mathcal X,\mathcal A)$ with transition kernel $P$ and common marginal probability measure $\pi$. Assume its stationary path law is ergodic under the left shift. For a function $u$ integrable with respect to $\pi$, write $Pu(x)=\int u(y)P(x,dy)$ where the integral exists, which is $\pi$-almost everywhere. Let $f:\mathcal X\to\mathbb R$ be measurable, square-integrable with respect to $\pi$, and centered, meaning $\int f\,d\pi=0$.

**Theorem.** If a measurable $g:\mathcal X\to\mathbb R$ with $\int g^2\,d\pi<\infty$ satisfies $f=g-Pg$ $\pi$-almost everywhere, then $n^{-1/2}\sum_{i=1}^n f(X_i)$ converges in distribution to $N(0,v)$, with

$$
v=\mathbb E[(g(X_1)-Pg(X_0))^2]=\int g^2\,d\pi-\int(Pg)^2\,d\pi.
$$

The expectation is for the stationary chain. If $v=0$, the limiting law is the point mass at zero. The same $v$ is the limit of $n^{-1}\mathbb E[(\sum_{i=1}^n f(X_i))^2]$.

## Proof sketch

The increments $D_i=g(X_i)-Pg(X_{i-1})$ for $i\ge 1$ are centered conditional on $X_0,\ldots,X_{i-1}$ by the Markov property. They are stationary and ergodic as functions of successive states, and square-integrable by the $L^2(\pi)$ contraction of $P$. For every integer $n\ge 1$, almost surely,

$$
\sum_{i=1}^n f(X_i)=\sum_{i=1}^n D_i+Pg(X_0)-Pg(X_n).
$$

The boundary term divided by $\sqrt n$ tends to zero in $L^2$ by stationarity. The stationary ergodic martingale difference CLT gives the weak limit. The increments are orthogonal in $L^2$ and each has second moment $v$, so the normalized martingale sum has second moment $v$ for every $n$. The vanishing $L^2$ norm of the normalized boundary term gives the stated second-moment limit as well.

## Depends on

- [Convergence in distribution through bounded continuous functions](../convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/weak-convergence-bounded-continuous.md).

## Proof depends on

- [Central limit theorem for stationary ergodic martingale differences](stationary-ergodic-martingale-difference-clt.md).
- The Markov conditional-expectation identity and the $L^2$ contraction of conditional expectation.
- Stability of weak convergence under a perturbation tending to zero in probability.

## Sources

- G. O. Roberts and J. S. Rosenthal, *General state space Markov chains and MCMC algorithms*, Probability Surveys 1 (2004), 20–71, <https://arxiv.org/pdf/math/0404033v4>: §5.3, Theorems 31–32 and proof of Theorem 32, p. 56. Theorem 32 obtains the ergodicity of the stationary chain from irreducibility and aperiodicity; the formulation here assumes stationary path ergodicity directly.
