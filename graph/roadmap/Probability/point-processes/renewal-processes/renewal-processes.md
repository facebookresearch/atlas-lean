# Renewal processes

On a probability space $(\Omega,\mathcal F,P)$, a *renewal process* is specified by independent,
identically distributed interarrival times $X_1,X_2,\ldots$. Each $X_n$ is a measurable map
from $\Omega$ to $\mathbb R$ with $X_n(\omega) \ge 0$ for every $\omega \in \Omega$. We require
$P(X_1 > 0) > 0$, but allow gaps of length zero.

The [renewal epochs](../poisson-processes/arrival-time.md) start at $t_0 = 0$ and satisfy
$t_n = X_1 + \cdots + X_n$ for $n \ge 1$. Thus on every path
$0 = t_0 \le t_1 \le t_2 \le \cdots$ and $X_n = t_n - t_{n-1}$ for $n \ge 1$.

For $t \ge 0$, the [counting process](../poisson-processes/count.md) $N(t)$ counts the indices
$n \ge 1$ with $t_n \le t$, including all renewals at zero but excluding $t_0$. When there are
finitely many such indices, $N(t) = \max\{n \ge 0 : t_n \le t\}$. With strictly positive gaps
this counts renewals in $(0,t]$. If there are infinitely many such indices, set $N(t) = 0$
by convention.

The *mean interarrival time* is the extended expectation $m = E[X_1] = \int_\Omega X_1\,dP$.
It is [strictly positive](mean-gap-pos.md) but may be infinite. The process is
*positive recurrent* exactly when $0 < m < \infty$ and *null recurrent* exactly when $m = \infty$.
The *rate* $\lambda = 1/m \in [0,\infty)$ is the real value of the extended reciprocal,
with [rate zero in the null recurrent case](rate-eq-zero-iff.md) ($1/\infty = 0$).

## Remarks

The source's claims beyond the statement above. Sigman (2018, §1.1) notes that
[the epochs tend to infinity almost surely](ae-tendsto-arrival-time.md).

Sigman (2009, §1.3, Definition 1.2) defines a
[Poisson process](rate-eq-and-is-poisson-process-count.md) of rate $\lambda > 0$ as a renewal
process with exponential interarrival times of mean $1/\lambda$.

## Sources

- K. Sigman, *Some basic renewal theory: The Renewal Reward Theorem*, IEOR 4106 lecture notes, Columbia University, 2018, [§1.1 and Remark 1, p. 1](https://www.columbia.edu/~ks20/4106-18-Fall/Notes-RRT.pdf#page=1).
- K. Sigman, *Notes on the Poisson Process*, IEOR 6711 lecture notes, Columbia University, 2009, [§1.1, Definition 1.1, p. 1](https://www.columbia.edu/~ks20/stochastic-I/stochastic-I-PP.pdf#page=1) and [§1.3, Definition 1.2, p. 3](https://www.columbia.edu/~ks20/stochastic-I/stochastic-I-PP.pdf#page=3).
