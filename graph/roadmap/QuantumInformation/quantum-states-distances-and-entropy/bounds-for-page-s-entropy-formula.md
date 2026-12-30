# Bounds for Page's entropy formula

For integers $1 \le m \le n$ let

$$
P(m, n) = \sum_{k = n+1}^{mn} \frac1k - \frac{m - 1}{2n} ,
$$

the value of the [average entanglement entropy](page-average-entanglement-entropy.md) in nats. Then

$$
\frac1{2mn} \le P(m, n) - \Bigl(\ln m - \frac m{2n}\Bigr) \le \frac1{2n} ,
$$

with equality on the right exactly for $m = 1$. Moreover $P(m, n) \le \ln m - \frac{m-1}{2n} \le \ln m$, with equality in $P(m,n) \le \ln m$ only for $m = 1$. For example $P(1, n) = 0$ and $P(2, 2) = \frac13$.

## Depends on

None.

## Proof depends on

None.

## Expansion

A good expansion compares the sum with the integral of $1/x$ by the trapezoid rule, for the lower bound, and by the midpoint rule, for the upper bound, as $1/x$ is convex.

## Related topics

- [Page's average entanglement entropy](page-average-entanglement-entropy.md)

## Sources

- The statement is derived here.
