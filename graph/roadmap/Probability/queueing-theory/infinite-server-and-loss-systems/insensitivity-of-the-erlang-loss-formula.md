# Insensitivity of the Erlang loss formula

In the M/G/$c$/$c$ loss system customers arrive according to a Poisson process of rate $\lambda > 0$; there are $c \ge 1$ servers, an arriving customer who finds a free server starts service immediately and one who finds all servers busy is lost; service times are i.i.d. copies of a nonnegative random variable $B$ with $E[B] < \infty$, independent of the arrivals. With $\rho = \lambda E[B]$, the limiting probability of $n$ customers in the system is

$$
p_n = \frac{\rho^n / n!}{\sum_{k=0}^{c} \rho^k / k!}, \qquad n = 0, 1, \dots, c,
$$

whatever the distribution of $B$. In particular the fraction of customers lost is given by [Erlang's loss formula](../markovian-queues/erlang-loss-formula.md) $B(c, \rho) = p_c$, which depends on the service-time distribution only through its mean, and the mean number of busy servers is $\rho(1 - B(c, \rho))$. For exponential service times this is the [stationary law of the Erlang loss system](../markovian-queues/stationary-law-of-the-erlang-loss-system.md).

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md)
- [Residual service process of the Erlang loss system](erlang-loss-residual-process.md): the occupancy and the lost arrivals.
- [Erlang's loss formula](../markovian-queues/erlang-loss-formula.md)

## Proof depends on

- [Stationary residual service in the Erlang loss system](erlang-loss-residual-stationarity.md): the joint law for $E[B]>0$. The zero-mean case needs no residual distribution.
- [Thinning of a Poisson process](../../point-processes/poisson-processes/thinning-2.md): arrivals whose service times exceed a given threshold.
- [Kolmogorov's zero–one law](../../foundations/independence-and-zero-one-laws/kolmogorov-s-zero-one-law/measure-zero-or-one-of-measurable-set-li.md): common empty epochs for systems driven by the same arrivals and service times.
- [Birkhoff's pointwise ergodic theorem](../../../Dynamics/ergodic-theory/ergodic-theorems-and-averages/birkhoff-ergodic-theorem/tendsto-birkhoff-average-cond-exp-ae.md): occupation times in the stationary process.
- [Poisson arrivals see time averages](../poisson-arrivals-see-time-averages.md): to read $p_c$ as the fraction of customers lost.

## Sources

- I. Adan and J. Resing, [*Queueing Systems*](https://iadan.win.tue.nl/queueing.pdf), Eindhoven University of Technology, 26 March 2015, §3.3, pp. 25–26 (notation for limiting probabilities), §3.5, p. 27 (arrival observations), and §11.2, p. 115, Example 11.2.1, (11.2) and the following mean occupancy formula. For general service times the notes point to item 7 of their bibliography, p. 121.
- S. Zachary, [*A note on insensitivity in stochastic networks*](https://arxiv.org/pdf/math/0611526v1), §2, pp. 2–6, Erlang specialization on p. 3 and Theorem 1, (1)–(2) (stationarity for general service times of finite positive mean). The [arXiv listing](https://arxiv.org/abs/math/0611526v1) of 17 November 2006, read 21 December 2026, records acceptance for *Journal of Applied Probability* 44(1), March 2007.
- S. Zachary and I. Ziedins, [*Loss networks*](https://arxiv.org/pdf/0903.0640v1), arXiv:0903.0640v1 (2009), §1, p. 2, (2), and §§2.1–2.2, pp. 4–5, (7)–(10) (stationary occupancy, acceptance probability and mean number in service).
