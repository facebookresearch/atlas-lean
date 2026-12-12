# Public-coin communication lower bound for inner product

For $n\in\mathbb N$, let

$$
\operatorname{Bits}(n)=\operatorname{Fin}(n)\to\mathbb Z/2\mathbb Z
$$

and define $\operatorname{IP}_n(x,y)$ to be true exactly when $\sum_i x_i y_i=1$ in $\mathbb Z/2\mathbb Z$.

Let $R$ be a finite nonempty type of public random strings, and let $P$ be a [public-coin protocol](../randomized-communication-protocols/public-coin-protocol.md): for each $r\in R$, $P$ chooses a [deterministic protocol](../np-completeness-of-deterministic-communication-c/protocol.md) $P_r$ on two inputs from $\operatorname{Bits}(n)$. Its [cost](../randomized-communication-protocols/public-coin-protocol-cost.md) is the largest [depth](../np-completeness-of-deterministic-communication-c/depth.md) of $P_r$ over all $r\in R$. For inputs $(x,y)$, its [error probability](../randomized-communication-protocols/error-prob.md) is the fraction of $r\in R$ for which the [output](../np-completeness-of-deterministic-communication-c/eval.md) of $P_r$ on $(x,y)$ differs from $\operatorname{IP}_n(x,y)$.

If

$$
\Pr_{r\in R}[P_r(x,y)\ne\operatorname{IP}_n(x,y)]\le \frac13
$$

for every $x,y\in\operatorname{Bits}(n)$, then

$$
\frac n2-\log_2 3\le \operatorname{cost}(P).
$$

## Remarks

The source's claims beyond the statement above. It states the discrepancy ingredients used to derive the lower bound as follows.

> **Theorem 5.2.** If the maximum discrepancy of every rectangle (or cylinder intersection) is at most $\gamma$, then every protocol with error $e$ computing the function must have communication at least $\log((1-2e)/\gamma)$.

> **Lemma 5.5.** For any rectangle $R$, the discrepancy of $R$ with respect to the inner product is at most $2^{-n/2}$.

## Sources

- A. Rao and A. Yehudayoff, *Communication Complexity and Applications*, Cambridge University Press, 2020, [early draft](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf#page=63), Chapter 5, Theorem 5.2 and Lemma 5.5.
