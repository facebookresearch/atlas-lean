# FCFS waiting time is independent of own service

Consider a stationary first-come first-served M/G/1 queue, with Poisson arrivals of rate $\lambda>0$ and independent, identically distributed nonnegative service requirements. The service requirements are independent of the arrival process and have common law $B$, with $0<\lambda\mathbb E B<1$. For a stationary arrival, let $W$ be its waiting time before service and let $B_{\mathrm{own}}$ be its own requirement. Then $W$ and $B_{\mathrm{own}}$ are independent. Its sojourn time is $S=W+B_{\mathrm{own}}$, so for $s>0$ its Laplace–Stieltjes transform satisfies

$$
\widetilde S(s)=\widetilde W(s)\widetilde B(s),\qquad \widetilde B(s)=\mathbb E[e^{-sB}].
$$

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md): the arrival process in the M/G/1 model.

## Proof

With first-come first-served service, the tagged wait is the work already ahead of the customer. Neither its own requirement nor the work brought by later arrivals changes how much must be served before it starts. In the causal stationary queue, the wait is determined by the arrival history through the customer's arrival and the earlier service requirements. Equivalently, the recursion for arrival-indexed waits uses only the preceding customer's wait and requirement and the interarrival time to the next customer.

The stationary arrival law samples arrivals by intensity, not by choosing the customer in service at an arbitrary time. For each event, conditioning on the arrival times and its predecessors' requirements leaves its own independent mark with law $B$. This conditioning can also be applied to the sum over arrivals in a fixed interval: the event times defining that sum do not depend on the marks. Dividing its expectation by the expected number of arrivals gives the same factorization under the stationary arrival law. Finally, by independence, the transform of the sum $W+B_{\mathrm{own}}$ is the product.

## Expansion

A sound expansion specifies the following prerequisites and links their statements.

- Construct the causal stationary FCFS wait as a function of the arrival times and the requirements of customers ahead of the tagged arrival, and carry independent service marking to the law at a stationary arrival.

## Sources

- I. Adan and J. Resing, *Queueing Systems*, Eindhoven University of Technology, March 26, 2015 edition, <https://www.win.tue.nl/~iadan/queueing.pdf>, §§7.4–7.5, p. 68, (7.8) for independence and factorization and (7.10) for the waiting-time recursion.
- J.-Y. Le Boudec, *Performance Evaluation of Computer and Communication Systems*, author's version 2.3.2, July 26, 2026, <https://leboudec.github.io/perfeval/book/perf.pdf>, §7.2.2 and (7.22), for sampling according to the arrival-event intensity.
