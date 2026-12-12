# Positive recurrence and the empty state of the M/G/1 departure chain

Consider the [M/G/1 departure chain](../the-embedded-markov-chain-of-the-mg1-queue.md) of a work-conserving, first-come first-served single-server queue with unlimited waiting space. The arrival rate is $\lambda>0$, and the service times are independent copies of a nonnegative random variable $B$, independent of the Poisson arrivals, with $0<E[B]<\infty$. Let $\rho=\lambda E[B]$.

The chain is positive recurrent if and only if $\rho<1$. Equivalently, it has a stationary probability distribution if and only if $\rho<1$. When it exists, this distribution is unique, and its probability $d_0$ of leaving an empty system at a departure is $1-\rho$. No moment assumption on the stationary queue length is made.

## Depends on

- [The embedded Markov chain of the M/G/1 queue](../the-embedded-markov-chain-of-the-mg1-queue.md)

## Proof depends on

- [Poisson arrivals during an independent service time](../poisson-arrivals-during-an-independent-service-time.md)
- [Foster's criterion for positive recurrence](../../../markov-chains/foster-lyapunov-criteria/foster-s-criterion-for-positive-recurrence.md)
- [Positive recurrence and stationary probability on a countable state space](../../../markov-chains/foster-lyapunov-criteria/stationary-probability-and-positive-recurrence.md)
- [Moments from generating functions and Laplace–Stieltjes transforms](../moments-from-generating-functions-and-laplace-stieltjes-transforms.md)

## Sources

- W. Whitt, [*The M/G/1 Queue*](https://www.columbia.edu/~ww2040/6711F12/lect1101.pdf), November 1, 2012, pp. 1–2, Theorem 0.1 and Step 3, for positive recurrence below unit load and the stationary probability criterion and empty-state mass.
- I. Adan and J. Resing, [*Queueing Systems*](https://www.win.tue.nl/~iadan/queueing.pdf), March 26, 2015, §7.2, pp. 62–64, for the departure recursion and the stationary generating-function identity leading to (7.4).
- R. Durrett, [*Probability: Theory and Examples*](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf), 5th ed., Cambridge University Press (2019), §5.5, Theorems 5.5.12 and 5.5.15, pp. 306–308, for the equivalence of positive recurrence and existence of a stationary probability, and for uniqueness. This citation is to the general theorems, not the service-start queue of Example 5.5.14.
