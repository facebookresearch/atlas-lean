# Kingman's bound for the GI/G/1 queue

Let $(U_i)_{i\ge1}$ and $(V_i)_{i\ge1}$ be independent sequences, each consisting of independent, identically distributed nonnegative real random variables. The $U_i$ are interarrival times and the $V_i$ are service times. Write $U=U_1$ and $V=V_1$. Assume $\mathbb E[U^2]+\mathbb E[V^2]<\infty$ and $\delta=\mathbb E[U]-\mathbb E[V]>0$. Let $W$ have the stationary waiting-time law of Lindley's recursion with increments $V_i-U_i$: the law of $\sup_{n\ge0}\sum_{i=1}^n(V_i-U_i)$, with the empty sum equal to zero. Then

$$
\mathbb E[W]\le\frac{\operatorname{Var}(U)+\operatorname{Var}(V)}{2\delta}<\infty.
$$

## Proof

For each positive integer $m$, set $U_i^{(m)}=\min(U_i,m)$ and $V_i^{(m)}=\min(V_i,m)$. Define $\delta_m=\mathbb E[U_1^{(m)}]-\mathbb E[V_1^{(m)}]$ and $M_m=\sup_{n\ge0}\sum_{i=1}^n(V_i^{(m)}-U_i^{(m)})$. Both truncated inputs converge in $L^2$ to the corresponding inputs, so their means and variances converge and $\delta_m>0$ for all sufficiently large $m$.

For those $m$, $M_m$ has the stationary waiting-time law of the bounded-input queue. In its idle-time identity, the unused interarrival time has mean $\delta_m$, so its second moment is at least $\delta_m^2$. Independence of the truncated inputs then gives

$$
\mathbb E[M_m]\le\frac{\operatorname{Var}(U_1^{(m)})+\operatorname{Var}(V_1^{(m)})}{2\delta_m}.
$$

For each fixed $n$, the truncated partial sum converges almost surely to the original partial sum. Since every truncated partial sum is at most $M_m$, the original all-time supremum is at most $\liminf_{m\to\infty}M_m$ almost surely. Fatou's lemma now gives the claimed bound. This argument neither assumes $\mathbb E[W^2]<\infty$ nor requires the truncated workloads to be monotone in $m$.

## Remarks

With $\mathbb E[U]=1$ and $0<\rho=\mathbb E[V]<1$, the bound is $(c_a^2+\rho^2c_s^2)/(2(1-\rho))$, where $c_a^2=\operatorname{Var}(U)$ and $c_s^2=\operatorname{Var}(V)/\rho^2$ are the squared coefficients of variation. For deterministic arrivals and positive service variance, the two-point service laws in Proposition 1 of the cited preprint approach this bound as their upper support point tends to infinity: the comparison queue with deterministic service has zero waiting time.

The bound is not exact in heavy traffic without a specified family of queues. For an integer $n\ge2$, let $V=1-1/n$, and let $U=1+n$ with probability $1/(n^2+1)$ and $U=V$ otherwise. Then $\mathbb E[U]=1$ and $\operatorname{Var}(U)=1$. No customer ever waits, but the bound is $n/2$.

The cited preprint is unrefereed. It supplies the bounded-input identity; the truncation above extends the bound to square-integrable inputs.

## Depends on

- [The supremum of the random walk is a stationary law of Lindley's recursion](stationary-law-of-the-lindley-recursion.md)

## Proof depends on

- [The stationary idle-time identity for bounded queue inputs](stationary-idle-time-identity-for-bounded-queue-inputs.md)

## Sources

- Johan van Leeuwaarden, *Worst-Case Mean Wait in GI/GI/1 Queues Given Two Moments* (2026), <https://arxiv.org/pdf/2612.14595>, §2, p. 3 (normalization and squared coefficients of variation); Proposition 1, pp. 4–5, especially equation (5) and the limiting formula; and the proof of Proposition 3, p. 8, equations (16)–(17) (bounded-input idle-time identity).
- Y. Chen and W. Whitt, "Algorithms for the upper bound mean waiting time in the GI/GI/1 queue", *Queueing Systems*, 2020, <https://doi.org/10.1007/s11134-020-09649-9>, Section 2.2, equation (2.6) (the Kingman upper bound), and definition (2.10) with Corollary 5.2 (tightness of Kingman's bound for deterministic arrivals as the upper point of the two-point service law tends to infinity).
- J. F. C. Kingman, "Some inequalities for the queue GI/G/1", *Biometrika* 49(3–4):315–324, 1962, where the bound is proved.
