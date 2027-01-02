# Mean contribution of a stationary stream of origins

Let $(T_n)$ be a countable family of random times in $\mathbb R$ with intensity $\lambda\in[0,\infty)$: the mean number of indices $n$ with $T_n\in B$ is $\lambda|B|$ for every Borel set $B$ with Lebesgue measure $|B|$. Let $(M_n)$ be random elements of a measurable space, all with the same law $\mu$, such that for each $n$ the mark $M_n$ is independent of the time $T_n$. Let $f(a,m)\ge0$ be a jointly measurable function of an age $a\ge0$ and a mark $m$, the contribution of an origin with the mark $m$ at the age $a$, and put

$$
A_t=\sum_{n:\,T_n\le t}f(t-T_n,M_n),\qquad t\in\mathbb R .
$$

1. For every $t$, $\ \mathbb E A_t=\lambda\int\int_0^\infty f(a,m)\,da\,\mu(dm)$, in $[0,\infty]$.
2. For every Borel set $B$, $\ \mathbb E\int_BA_t\,dt=\lambda\,|B|\int\int_0^\infty f(a,m)\,da\,\mu(dm)$, with $0\cdot\infty=0$.
3. Let $f$ have values in $\mathbb R$ with $\int\int_0^\infty|f(a,m)|\,da\,\mu(dm)<\infty$. Put

    $$
    Z_t=\sum_{n:\,T_n\le t}|f(t-T_n,M_n)|\in[0,\infty],\qquad
    \tilde A_t=\begin{cases}\sum_{n:\,T_n\le t}f(t-T_n,M_n)&\text{if }Z_t<\infty,\\0&\text{if }Z_t=\infty.\end{cases}
    $$

    Both are jointly measurable in $t$ and $\omega$. For each fixed $t$, almost surely $Z_t<\infty$, so the series for $A_t$ converges absolutely with the sum $\tilde A_t$, and item 1 holds for $\tilde A_t$. For every Borel set $B$ with $|B|<\infty$, almost surely the set $\{t\in B:Z_t=\infty\}$ has Lebesgue measure $0$ and $\int_B|\tilde A_t|\,dt<\infty$, and item 2 holds for $\tilde A$ in place of $A$.

Neither the independence of different origins nor a Poisson law of the times is needed.

For example, let the marks be paths $X$ with a measurable lifetime $\tau$, for which $(a,X)\mapsto X_a$ is jointly measurable, let $g$ be measurable, and let $f(a,X)=g(X_a)$ for $a<\tau$ and $f(a,X)=0$ otherwise; let $g\ge0$, or $\mathbb E\int_0^\tau|g(X_a)|\,da<\infty$ for the signed case of item 3. Then the mean of the sum of $g$ over all origins that are alive at a given time is $\lambda\,\mathbb E\int_0^\tau g(X_a)\,da$. For $g=1$ this is the mean number of origins alive, $\lambda\,\mathbb E\tau$.

## Depends on

- [Point processes and the count σ-algebra](point-process.md)

## Proof depends on

- [Monotone convergence theorem](../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md), for the means of countable sums of nonnegative terms
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md), for the product law of each pair $(T_n,M_n)$ and for the integration over time

## Related results

- [Campbell's formula](../poisson-point-processes/lintegral-lintegral.md), for a Poisson process; the argument here uses only the intensity measure of the times and the law of each mark, not a Poisson law
- [Little's law](../../queueing-theory/littles-law/littles-law.md), the statement on averages in time for given sequences of arrivals and sojourn times

## Expansion

The proof integrates first over the mark and then over the time of an origin. No further steps need pages.

## Sources

- J. F. C. Kingman, *Poisson Processes*, Oxford University Press, 1993, Chapters 3 and 5 (not read; unverified), for sums over points and marked points, as background.

The statement in this form and its proof are derived here.
