# Kingman's heavy-traffic exponential limit for the GI/G/1 queue

In heavy traffic, the stationary waiting time of a single-server queue, scaled by $1-\rho$, is approximately exponential with a mean determined by the two variances.

**Theorem (Kingman's heavy-traffic limit).** For each $k$ let a stable GI/G/1 FIFO queue have i.i.d. interarrival times $A^{(k)}$ and i.i.d. service times $S^{(k)}$, independent of each other, with means $1/\lambda_k$ and $\mathbb E S^{(k)}$, traffic intensity $\rho_k=\lambda_k\mathbb E S^{(k)}<1$, and variances $\sigma^2_{a,k}$ and $\sigma^2_{s,k}$. Assume $\rho_k\to1$, $\lambda_k\to\lambda\in(0,\infty)$, $\sigma^2_{a,k}\to\sigma_a^2$, $\sigma^2_{s,k}\to\sigma_s^2$ with $\sigma_a^2+\sigma_s^2>0$, and that $\{(A^{(k)})^2\}$ and $\{(S^{(k)})^2\}$ are uniformly integrable. Let $W_k$ have the stationary waiting-time distribution of the $k$-th queue. Then for every $x\ge0$,

$$\lim_{k\to\infty}\Pr\Bigl(\frac{2(1-\rho_k)}{\lambda_k(\sigma^2_{a,k}+\sigma^2_{s,k})}\,W_k>x\Bigr)=e^{-x}.$$

## Expansion

Represent the stationary waiting time as the supremum of the random walk with increments S - A by Lindley's recursion. Show that, after scaling space by (1 - rho) and time by (1 - rho)^{-2}, the walk converges to a Brownian motion with negative drift, using the uniform integrability for a functional central limit theorem along the triangular array. Identify the supremum of Brownian motion with drift as exponential, and justify the interchange of limit and supremum by Kingman's moment bound.

## Depends on

- [Lindley's recursion and the maximum of the random walk](../lindley-recursion/lindley-recursion-and-the-maximum-of-the-reversed-walk.md)
- [The supremum of the random walk is a stationary law of Lindley's recursion](../lindley-recursion/stationary-law-of-the-lindley-recursion.md)

## Proof depends on

- [Kingman's bound for the GI/G/1 queue](../lindley-recursion/kingman-s-bound-for-the-gi-g-1-queue.md)
- [Donsker's invariance principle](../../central-limit-theorems/donsker-s-invariance-principle/donsker-invariance-principle.md)

## Sources

- J. F. C. Kingman, On queues in heavy traffic, Journal of the Royal Statistical Society Series B 24 (1962), 383-392, <https://doi.org/10.1111/j.2517-6161.1962.tb00465.x>.
- S. Asmussen, Applied Probability and Queues, 2nd ed., Springer (2003), Chapter X, <https://doi.org/10.1007/b97236>.
