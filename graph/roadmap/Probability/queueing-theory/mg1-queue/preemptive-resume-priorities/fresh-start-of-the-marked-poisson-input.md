# Fresh start of the marked Poisson input after a stopping time

Consider finitely many classes, each with its own Poisson arrival stream of rate $\lambda_j>0$ and independent service requirements, the streams and the requirements all independent. Record the input as the process whose $j$th pair of coordinates counts the class-$j$ arrivals in $[0,t]$ and accumulates their service requirements. That process is a Lévy process: each coordinate pair is a compound Poisson process, and compound Poisson processes are Lévy processes.

Let $\tau$ be an almost surely finite stopping time of the input filtration. Then the shifted input $(X_{t+\tau}-X_\tau)_{t\ge0}$ is again a Lévy process, it is independent of the history up to $\tau$, and it has the same finite-dimensional distributions as the original input. In queueing terms, the marked arrivals after such a time are independent of what happened before it and follow their original joint law, which is what lets the work arriving during one customer's service be analysed as a fresh copy of the input.

## Depends on

- [Poisson process](../../../point-processes/poisson-processes/is-poisson-process.md)

## Sources

- R. L. Schilling, [*An Introduction to Lévy and Feller Processes*](https://arxiv.org/pdf/1603.00251v2), course notes of 2016, read 12 December 2026: Theorem 3.4, that a compound Poisson process is a Lévy process, and Theorem 4.12, the strong Markov property for Lévy processes, with its two parts, independence of the history up to the stopping time and equality of the finite-dimensional distributions.
