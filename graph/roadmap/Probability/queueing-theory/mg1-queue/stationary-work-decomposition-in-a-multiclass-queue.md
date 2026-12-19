# Stationary work decomposition in a multiclass queue

Consider a stationary single-server queue with finitely many customer classes, positive arrival intensities $\lambda_i$, and service at unit speed without interruption. The class arrival streams need not be Poisson. There is no loss of customers, and every customer starts service after a finite wait. Given the arrival times and classes, the service requirements are independent, and the requirement of a class-$i$ customer has the law of a nonnegative random variable $B_i$ with positive finite mean. The discipline chooses the next customer without using the service requirements of customers not yet started, or information about those requirements other than class. Assume the stationary workload has finite mean.

Write $\mathbb E_i$ for expectation at a stationary class-$i$ arrival (its Palm law), $W_i$ for its wait before service, and $L_i^q$ for the number of class-$i$ customers waiting, excluding service, at a stationary time. At a stationary time let $V$ be the total unfinished work. With $\rho_i=\lambda_i\mathbb E_i B_i$, the probability that the server is serving class $i$ is $\rho_i$. If $R_i$ is its remaining work conditional on being in class-$i$ service at that time, then

$$
\begin{aligned}
\mathbb E L_i^q &= \lambda_i\mathbb E_i W_i, \\
\mathbb E V &= \sum_i \mathbb E L_i^q\,\mathbb E_i B_i + \sum_i \rho_i\,\mathbb E R_i, \\
\rho_i\,\mathbb E R_i &= \frac{\lambda_i}{2}\mathbb E_i[B_i^2].
\end{aligned}
$$

Here $R_i$ is observed in service at a time, not at a customer's arrival. Its mean depends on the class service law, not on the service order.

## Expansion

A sound expansion specifies the following prerequisites and links their statements.

- State the stationary marked arrival formula for a nonnegative age-dependent contribution, with the mark law sampled at the class-$i$ events.
- Establish that the wait before service is independent of the customer's own requirement under the class law and the stated size-blind discipline.

## Sources

- I. Adan and J. Resing, *Queueing Systems*, Eindhoven University of Technology, March 26, 2015 edition, <https://www.win.tue.nl/~iadan/queueing.pdf>, §9.4, pp. 93–94, especially (9.8) for waiting and residual work under a service order independent of job sizes.
- J.-Y. Le Boudec, *Performance Evaluation of Computer and Communication Systems*, author's version 2.3.2, July 26, 2026, <https://leboudec.github.io/perfeval/book/perf.pdf>, §§7.2.2 and 7.3.2, (7.22), (7.38)–(7.40), and Theorems 7.5–7.6, for event-sampled Palm means, the stationary marked load identity and stationary Little's law.
