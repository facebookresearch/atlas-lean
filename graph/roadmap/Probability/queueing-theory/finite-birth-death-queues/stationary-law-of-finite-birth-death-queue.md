# Blocking and throughput of finite-capacity and finite-source queues

The finite birth–death invariant law, specialized to the single-server finite waiting room and the single-server finite-source queue, gives closed-form state laws, blocking probability, throughput and the law seen by arrivals. The two models differ in one key way: only the first has Poisson offered arrivals.

## Setting

Both models are the ones defined on the dependency page. Rates are fixed constants $\lambda>0$ and $\mu>0$. Use the work-conserving single server and independent clocks specified in the model. $X_t$ is the number of customers present.

- **Finite waiting room** (M/M/1/K) with integer capacity $K\ge 1$, counting the customer in service. Offered arrivals form a Poisson process of rate $\lambda$. An arrival that finds $X_{t-}=K$ is blocked and lost, with no retrial. The state space is $\{0,1,\dots,K\}$. The birth rates are $\lambda_n=\lambda$ for $0\le n\le K-1$, and the death rates are $\mu_n=\mu$ for $1\le n\le K$.
- **Finite source** (M/M/1//N) with integer population $N\ge 1$. Each customer not in the system generates a request after an independent exponential time of rate $\lambda$. The state space is $\{0,1,\dots,N\}$. The birth rates are $\lambda_n=(N-n)\lambda$ for $0\le n\le N-1$, and the death rates are $\mu_n=\mu$ for $1\le n\le N$. No arrival is ever blocked.

Write $\rho=\lambda/\mu>0$ in both models. Both chains are irreducible on a finite state space, so each has a unique invariant law $\pi$ with $\pi_n>0$ for all $n$. Take the chains in stationarity. Throughput here is the expected number of transitions of the specified kind per unit time.

## Theorem

**(a) Finite waiting room.** For $0\le n\le K$,

$$
\pi_n=\begin{cases}\dfrac{(1-\rho)\,\rho^{n}}{1-\rho^{K+1}}, & \rho\neq 1,\\[2ex] \dfrac{1}{K+1}, & \rho=1.\end{cases}
$$

The denominator $1-\rho^{K+1}$ is nonzero because $\rho>0$, $\rho\ne 1$ and $K+1\ge 2$.

Offered arrivals satisfy the lack-of-anticipation condition: future increments of the offered Poisson process are independent of the joint history of attempts and the system through $t$. Under that condition:

1. **Blocking.** An offered arrival in stationarity finds the system full with probability $\pi_K$. This is the blocking probability:

$$
P_{\mathrm{block}}=\pi_K=\begin{cases}\dfrac{(1-\rho)\rho^{K}}{1-\rho^{K+1}}, & \rho\ne 1,\\[2ex] \dfrac{1}{K+1}, & \rho=1.\end{cases}
$$

   More generally, the distribution just before a typical offered arrival is $\pi$.

2. **Throughput.** The stationary admitted-arrival and departure rates are equal:

$$
\lambda(1-\pi_K)=\mu(1-\pi_0)=\begin{cases}\lambda\,\dfrac{1-\rho^{K}}{1-\rho^{K+1}}, & \rho\ne 1,\\[2ex] \lambda\,\dfrac{K}{K+1}, & \rho=1.\end{cases}
$$

**(b) Finite source.** For $0\le n\le N$,

$$
\pi_n=\pi_0\,\frac{N!}{(N-n)!}\,\rho^{n},\qquad \pi_0=\Bigl(\sum_{m=0}^{N}\frac{N!}{(N-m)!}\,\rho^{m}\Bigr)^{-1}.
$$

The sum is at least $1$, so $\pi_0\in(0,1]$ is well defined. Let $L=\sum_{n=0}^{N}n\,\pi_n$. Then:

1. **Throughput.** The stationary failure rate equals the stationary repair-completion rate:

$$
\lambda\,(N-L)=\mu\,(1-\pi_0).
$$

   Here $N-L=\sum_{n}(N-n)\pi_n\ge N\pi_0>0$.

There is no state-independent offered arrival rate in the finite-source model: the failure rate in state $n$ is $(N-n)\lambda$. Do not use the full-room blocking formula for this system.

## Proof

*Invariant laws.* By the [stationary law of a finite birth–death chain](../../markov-chains/birth-death-processes/stationary-law-of-a-finite-birth-death-chain.md), the unique invariant law has the following form:

$$
\pi_n=\pi_0\prod_{j=1}^{n}\frac{\lambda_{j-1}}{\mu_j}
$$

The normalizing constant is a finite sum of positive terms, so $\pi_0$ is well defined.

For (a) the product is $\rho^{n}$. The normalization is $\sum_{n=0}^{K}\rho^n=(1-\rho^{K+1})/(1-\rho)$ when $\rho\ne 1$, and $K+1$ when $\rho=1$.

For (b) the product is the following, which gives the stated law:

$$
\prod_{j=1}^{n}\frac{(N-j+1)\lambda}{\mu}=\frac{N!}{(N-n)!}\rho^{n}
$$

*Blocking and throughput.* The offered Poisson clock does not anticipate the state, so PASTA gives the pre-arrival law $\pi$ in the finite waiting-room model. Its admission rate is $\lambda(1-\pi_K)$. In stationarity the intensity of each possible transition is its conditional rate weighted by the probability of its starting state. Thus departures have rate $\mu(1-\pi_0)$. In the finite-source model the total failure intensity averages to $\sum_n\pi_n(N-n)\lambda=\lambda(N-L)$ instead. In both models summing the adjacent detailed-balance equalities gives equality of upward and downward rates. The displayed waiting-room formulas follow by substituting the normalized probabilities, using the uniform law when $\rho=1$.

## Remarks

- In (a), the identity $\lambda(1-\pi_K)=\mu(1-\pi_0)$ holds for every $\rho>0$. No stability condition such as $\rho<1$ is needed, because the state space is finite.
- As $K\to\infty$ with $\rho<1$, the law in (a) tends to the geometric M/M/1 stationary law. As $\rho\to 1$, the $\rho\ne 1$ formula tends continuously to the uniform law.

## Depends on

- [Finite-capacity and finite-source queues](finite-birth-death-queue.md)

## Proof depends on

- [Finite-capacity and finite-source queues](finite-birth-death-queue.md)
- [Stationary law of a finite birth–death chain](../../markov-chains/birth-death-processes/stationary-law-of-a-finite-birth-death-chain.md)
- [Poisson arrivals see time averages](../poisson-arrivals-see-time-averages.md)

## Sources

- A. R. Odoni, [*Queueing Systems: Lecture 2*, PDF p. 3, upper panel](https://ocw.mit.edu/courses/1-203j-logistical-and-transportation-planning-methods-fall-2006/lec6.pdf#page=3), MIT, 2006. The state diagram and two displays give the truncated geometric probabilities and admitted rate $\lambda(1-\pi_K)$. Larson and Odoni, [§4.6.3, equation (4.54) and the two points below it](https://web.mit.edu/urban_or_book/www/book/chapter4/4.6.3.html), also give the uniform case $\rho=1$ and identify $\pi_K$ as the fraction of attempts lost.
- I. Glaropoulos, [exercise 6.6, figure 1 and equations (2), (5)–(6), p. 2](https://www.kth.se/social/upload/50a97814f2765402310e8640/chapter8.pdf#page=2). Equation (2) gives weights $(\mu/\lambda)^i/i!$ indexed by working machines. Set $i=N-n$ and normalize over **all** $N+1$ states to obtain the masses here. Equation (5) gives the busy probability and (6) averages the failure rate. Multiplying the busy probability by the repair rate gives the departure throughput; the equality to the failure throughput is the adjacent-balance sum in the proof.
- R. W. Wolff, [Poisson Arrivals See Time Averages](https://doi.org/10.1287/opre.30.2.223), *Operations Research* 30 (1982), 223–231, for the pre-arrival observation in the finite-capacity model only.
