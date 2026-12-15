# Positive recurrence of the M/G/1 departure chain

Consider a work-conserving, first-come first-served queue with one server and unlimited waiting space. Arrivals form a Poisson process of rate $\lambda>0$. The service times are i.i.d. copies of a nonnegative random variable $B$, independent of the arrival process. Assume $0<E[B]<\infty$ and write $\rho=\lambda E[B]$. Let $X_k$ count the customers left in the system just after departure $k$.

The chain $(X_k)$ on the nonnegative integers is positive recurrent if and only if $\rho<1$. In that case it has a unique stationary probability distribution $(d_n)_{n\ge 0}$, with $d_0=1-\rho$. For every initial state $i$ and every $n\ge 0$,

$$
\lim_{k\to\infty} P(X_k=n\mid X_0=i)=d_n.
$$

## Depends on

- [The embedded Markov chain of the M/G/1 queue](the-embedded-markov-chain-of-the-mg1-queue.md)

## Proof depends on

- [Poisson arrivals during an independent service time](poisson-arrivals-during-an-independent-service-time.md)
- [Foster's criterion for positive recurrence](../../markov-chains/foster-lyapunov-criteria/foster-drift-criterion-for-positive-recurrence.md)
- [Moments from generating functions and Laplace–Stieltjes transforms](moments-from-generating-functions-and-laplace-stieltjes-transforms.md)

## Expansion

The remaining proof prerequisite is the convergence theorem for an irreducible, aperiodic, positive recurrent discrete-time Markov chain on a countable state space: from each initial state the transition probabilities converge to the unique stationary law.

## Sources

- I. Adan and J. Resing, [*Queueing Systems*](https://www.win.tue.nl/~iadan/queueing.pdf), March 2015, §§7.1–7.2, pp. 61–64: the departure recursion, transition probabilities (7.2), balance equations (7.3), and normalization before (7.4).
- V. Sharma, [*Stochastic Processes and Queueing Theory*, Lecture 12](https://parimal.ece.iisc.ac.in/courses/spqt/2019/lecture-12.pdf), Spring 2019, §3.6: irreducibility, aperiodicity and the linear drift test for the departure chain.
- W. Whitt, [*The M/G/1 Queue*](https://www.columbia.edu/~ww2040/6711F12/lect1101.pdf), November 1, 2012, Theorem 0.1 and Step 3 of its proof: convergence to stationarity, the necessary and sufficient load condition, and the mass at zero.
