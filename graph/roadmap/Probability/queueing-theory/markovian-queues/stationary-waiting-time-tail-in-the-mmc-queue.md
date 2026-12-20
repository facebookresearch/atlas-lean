# Stationary waiting-time tail in the M/M/c queue

Let $c\ge 1$ be an integer. Consider a first-come, first-served M/M/$c$ queue with $c$ identical servers and unlimited waiting space. Arrivals form a Poisson process of rate $\lambda>0$. Service times are independent exponentials of rate $\mu>0$, independent of the arrival process. Suppose the offered load $a=\lambda/\mu$ satisfies $a<c$.

Let $W$ be the time a typical arrival in steady state waits before service begins, with $W=0$ for immediate service. Let $C(c,a)$ be the Erlang-C probability that the arrival finds all $c$ servers busy. For every $t\ge 0$,

$$
\Pr(W>t)=C(c,a)e^{-(c\mu-\lambda)t}.
$$

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md)
- [The Erlang-C delay probability and the mean wait in the M/M/s queue](erlang-c-delay-probability-and-mean-wait.md): $C(c,a)$ is $\Pi_W$ with $s=c$.

## Proof depends on

- [Balance distribution of the M/M/s queue](mms-balance-distribution.md): the geometric tail of the balance masses.
- [Poisson arrivals see time averages](../poisson-arrivals-see-time-averages.md): sample the number in the system just before each arrival.
- [The memoryless property characterizes the exponential law](../../distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/memoryless-property-characterizes-the-exponential-law.md): the memoryless direction for residual service times.
- [Competing exponential clocks](../../distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/competing-exponential-clocks.md): the rate of the next completion while all servers are busy.
- [Arrival times of exponential interarrivals are Erlang](../../point-processes/poisson-processes/has-law-arrival-time.md): the law of the sum of the $n+1$ intervals.
- [Erlang tail formula](../../distributions/continuous/gamma-and-chi-square-laws/gamma-distribution/incomplete-gamma-tail/gamma-measure-real-ioi-nat-cast-add-one.md): the inner finite sum with its exponential factor.

## Expansion

- Link the occupation law used in the Poisson sampling step: for each integer $j\ge 0$, the long-run fraction of time with $j$ customers in the system equals $\pi_j$.
- Link the conditional law of the completion intervals given that the arrival sees $c+n$ customers: the $n+1$ intervals up to service entry are independent, each exponential of rate $c\mu$.

## Sources

- I. Adan and J. Resing, [*Queueing Systems*](https://iadan.win.tue.nl/queueing.pdf#page=46), Eindhoven University of Technology, March 26, 2015, §5.3, p. 46, the conditioning formula and the unnumbered calculation of $P(W>t)$ immediately before the conditional tail. See also §§5.1–5.2, pp. 43–45, including (5.1), for the equilibrium masses, delay probability and completion times; §§2.4.3–2.4.4, pp. 13–14, for exponential clocks and the Erlang distribution; §§3.1, 3.3 and 3.5, pp. 23–25 and 27, for the queue conventions and Poisson sampling.
