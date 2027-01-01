# Square integrability of stationary waiting for bounded queue inputs

Let $(U_i)_{i\ge1}$ and $(V_i)_{i\ge1}$ be independent sequences, each consisting of independent, identically distributed nonnegative real random variables. Assume $U_1$ and $V_1$ are almost surely bounded and $\mathbb E[V_1]<\mathbb E[U_1]$. Let $W$ have the stationary waiting-time law given by the all-time supremum of the random walk with increments $V_i-U_i$, including the initial value zero. Then $\mathbb E[W^2]<\infty$.

## Proof

Set $X_i=V_i-U_i$, $S_0=0$, and $S_n=\sum_{i=1}^n X_i$ for $n\ge1$. For each $n\ge0$, the waiting time after $n$ updates of Lindley's recursion started at zero has the law of $\max_{0\le k\le n}S_k$ by the finite-horizon reversed-walk representation. These maxima increase to the supremum defining the stationary law.

Since $X_1$ is bounded, the function $t\mapsto\mathbb E[e^{tX_1}]$ is differentiable at zero, where its value is one and its derivative is $\mathbb E[X_1]<0$. Thus some $\theta>0$ satisfies $q=\mathbb E[e^{\theta X_1}]<1$. For a real threshold $x\ge0$, independence, Markov's inequality, and a union bound yield

$$
\mathbb P(W>x)\le\sum_{n\ge1}\mathbb P(S_n>x)\le e^{-\theta x}\sum_{n\ge1}q^n=\frac{q}{1-q}e^{-\theta x}.
$$

Integrating this bound against $2x\,dx$ on $[0,\infty)$ gives $\mathbb E[W^2]<\infty$.

## Remarks

The cited work is an unrefereed preprint. It invokes the finite-second-moment fact in the proof of the idle-time identity; the argument above supplies the exponential-tail justification.

## Depends on

- [The supremum of the random walk is a stationary law of Lindley's recursion](stationary-law-of-the-lindley-recursion.md)

## Proof depends on

- [Reversal identifies the finite-horizon workload law](finite-horizon-lindley-reversal-law.md)

## Sources

- Johan van Leeuwaarden, *Worst-Case Mean Wait in GI/GI/1 Queues Given Two Moments* (2026), <https://arxiv.org/pdf/2612.14595>, §2, p. 4, proof of Proposition 1 immediately before equation (5), and §3.3, p. 8, proof of Proposition 3 immediately before equation (16).
