# Fresh start of the marked Poisson input after a stopping time

Let there be $K$ classes, class $j$ arriving by a Poisson process of rate $\lambda_j>0$ and carrying service requirements that are independent and identically distributed with the nonnegative law $B_j$, all the streams and requirements independent of one another. Record the input as the $\mathbb R^{2K}$-valued process $X=(X_t)_{t\ge0}$ whose $j$th pair of coordinates counts the class-$j$ arrivals in $[0,t]$ and accumulates their service requirements.

Then $X$ is a Lévy process: each class's pair, read as an $\mathbb R^{2K}$-valued process supported on its two coordinates, is a compound Poisson process and so a Lévy process, and a sum of independent Lévy processes is again one.

Write $\mathcal F^X_t=\sigma(X_r:r\le t)$ and let $\tau$ be an almost surely finite $\mathcal F^X$-stopping time. Then $Y=(X_{t+\tau}-X_\tau)_{t\ge0}$ is again a Lévy process, it is independent of $\mathcal F^X_{\tau+}$, which contains the history $\mathcal F^X_\tau$, and it has the same finite-dimensional distributions as $X$.

## Depends on

- [Poisson process](../../../point-processes/poisson-processes/is-poisson-process.md)
- [Lévy process](../../../infinite-divisibility-regular-variation/levy-processes-and-functional-limits/levy-process-definition.md)

## Sources

- R. L. Schilling, [*An Introduction to Lévy and Feller Processes*](https://arxiv.org/pdf/1603.00251v2), course notes of 2016, read 12 December 2026; published in *From Lévy-Type Processes to Parabolic SPDEs*, Birkhäuser (2017), ISBN 978-3-319-34119-4, whose text was not checked here. Theorem 3.4, that a compound Poisson process is a Lévy process; Lemma 7.2, that a sum of independent Lévy processes is a Lévy process; and Theorem 4.12, the strong Markov property for Lévy processes, with its two parts.
