# Iglehart-Whitt heavy-traffic functional central limit theorem

Near critical load, the diffusion-scaled queue length of a multiserver queue converges to a reflected Brownian motion with drift.

**Theorem (Iglehart–Whitt).** Fix $s\ge1$ and $\mu>0$. Let $(u_k)_{k\ge1}$ be i.i.d. positive random variables with mean $1$ and variance $c_a^2$, and $(v_k)_{k\ge1}$ i.i.d. positive random variables with mean $1$ and variance $c_s^2$, independent of $(u_k)$, with $c_a^2+c_s^2>0$. For each $n$ consider a GI/G/$s$ FIFO queue, initially empty, in which the $k$-th interarrival time is $u_k/\lambda_n$ and the $k$-th service time is $v_k/\mu$, and let $Q_n(t)$ be the number of customers in the system. Assume $\rho_n=\lambda_n/(s\mu)\to1$ with $\sqrt n(1-\rho_n)\to\beta\in\mathbb R$. Then

$$\Bigl(\frac{Q_n(nt)}{\sqrt n}\Bigr)_{t\ge0}\xrightarrow{d}\bigl(R(t)\bigr)_{t\ge0}\quad\text{in }D([0,\infty))\text{ with the }J_1\text{ topology},$$

where $R=\Phi(X)$ is the image under the Skorokhod reflection map $\Phi(x)(t)=x(t)-\min\bigl(0,\inf_{u\le t}x(u)\bigr)$ of a Brownian motion $X$ started at $0$ with drift $-\beta s\mu$ and variance $s\mu(c_a^2+c_s^2)$ per unit time.

## Expansion

Write the queue length as the reflection of a netput process formed by the arrival counting process minus the potential service completions of the s servers. Prove a functional central limit theorem for the renewal counting processes built from the fixed laws of u and v, by Donsker's theorem and the random time-change argument. Show that the cumulative idleness of servers is negligible on the diffusion scale except when the queue is near zero, so the queue length is asymptotically the reflection of the netput, and apply the continuity of the reflection map; since the limit is continuous, J1 convergence is uniform on compacts.

## Depends on

- [Lévy's identity for reflected Brownian motion and local time](../../stochastic-calculus/one-dimensional-diffusions/brownian-local-time-and-excursions/levy-identity-reflected-brownian-motion-and-local-time.md)
- [Lindley's recursion and the maximum of the random walk](../lindley-recursion/lindley-recursion-and-the-maximum-of-the-reversed-walk.md)

## Proof depends on

- [Donsker's invariance principle](../../central-limit-theorems/donsker-s-invariance-principle/donsker-invariance-principle.md)
- [Lévy's identity for reflected Brownian motion and local time](../../stochastic-calculus/one-dimensional-diffusions/brownian-local-time-and-excursions/levy-identity-reflected-brownian-motion-and-local-time.md)
- [Renewal processes](../../point-processes/renewal-processes/renewal-processes.md)

## Sources

- D. L. Iglehart and W. Whitt, Multiple channel queues in heavy traffic. I, Advances in Applied Probability 2 (1970), 150-177, <https://doi.org/10.2307/3518347>.
- W. Whitt, Stochastic-Process Limits, Springer (2002), Chapter 9, <https://doi.org/10.1007/b97479>.
