# The stationary idle-time identity for bounded queue inputs

Let $U$ and $V$ be independent, almost surely bounded nonnegative real random variables, representing interarrival and service times. Assume $\delta=\mathbb E[U]-\mathbb E[V]>0$. Let $W$ have the stationary waiting-time law given by the all-time supremum of the random walk of independent copies of $V-U$, including the initial value zero. Take $W$ independent of the fresh pair $(U,V)$. Write $x^+=\max(0,x)$ for a real number $x$, and let $I=(U-W-V)^+$ be the unused portion of the next interarrival time. Then

$$
\mathbb E[I]=\delta,\qquad 2\delta\,\mathbb E[W]=\mathbb E[(V-U)^2]-\mathbb E[I^2].
$$

Equivalently, $2\delta\,\mathbb E[W]=\operatorname{Var}(U)+\operatorname{Var}(V)-\operatorname{Var}(I)$.

## Proof

Set $X=V-U$ and $W'=(W+X)^+$. Then $W'-I=W+X$, $W'I=0$, and $W'$ has the same law as $W$. The bounded-input square-integrability lemma gives $\mathbb E[W^2]<\infty$; also $0\le I\le U$. Taking expectations of the first identity gives $\mathbb E[I]=-\mathbb E[X]=\delta$. Squaring it gives $(W')^2+I^2=W^2+2WX+X^2$. Taking expectations, cancelling the stationary second moments, and using independence of $W$ and $X$ gives the second identity. The variance form follows from independence of $U$ and $V$ and from $\mathbb E[I]^2=\mathbb E[X]^2$.

## Remarks

The cited work is an unrefereed preprint. This is the bounded-input identity used there before taking a limit in the service distribution.

## Depends on

- [The supremum of the random walk is a stationary law of Lindley's recursion](stationary-law-of-the-lindley-recursion.md)

## Proof depends on

- [Square integrability of stationary waiting for bounded queue inputs](square-integrability-for-bounded-queue-inputs.md)

## Sources

- Johan van Leeuwaarden, *Worst-Case Mean Wait in GI/GI/1 Queues Given Two Moments* (2026), <https://arxiv.org/pdf/2612.14595>, §2, p. 4, proof of Proposition 1, equation (5), and §3.3, p. 8, proof of Proposition 3, equations (16)–(17). The first-moment relation follows by taking expectations before squaring the same recursion.
