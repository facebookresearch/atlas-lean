# The $\mathcal A_6$ contribution from one interval

Use the notation of [the Nguyen–Pomerance subfamilies](../nguyen-pomerance-subfamilies.md), $\nu$ as in
[the bounds on the partner](a6-partner-prime-power-bound.md), and $L_k = L(e^k)$. For each $k$ in the
ranges of $\nu$ (even pairs with $k \ge 750$, odd pairs with $k \ge 1500$),

$$
\sum_{\substack{e^{k-1} < n < e^k \\ n \text{ or } n' \in \mathcal A_6}}
\Bigl(\frac{1}{n} + \frac{1}{n'}\Bigr)
< e^{-0.15k} + \frac{6(\nu + 1)\nu}{L_k^{3/2}} + \frac{\nu + 1}{(k-1)^2}.
$$

The source bounds the sum by $\int_{e^{k-1}}^{e^k} (\nu + 1) N(t)\, t^{-2}\, dt$, then by the integral
of $(\nu + 1)t^{-1.16} + 6(\nu + 1)\nu L_k^{-3/2} t^{-1} + (\nu + 1) t^{-2}$, which evaluates to at
most the right-hand side.

## Depends on

- [The Nguyen–Pomerance subfamilies of the amicable numbers](../nguyen-pomerance-subfamilies.md)
- [Bounds on the partner of an $\mathcal A_6$ number](a6-partner-prime-power-bound.md)

## Proof depends on

- [Counting the $\mathcal A_6$ numbers up to $t$](a6-counting-function-bound.md), for the bound on $N(t)$

## Expansion

This node is still to be broken down. Two deductions are left implicit in the source: the
partial-summation step from the sum over $n$, with the multiplier $\nu + 1$, to the integral of
$(\nu + 1) N(t) t^{-2}$ (its boundary terms are not written), and the step from the bound on $N(t)$ to
the displayed integrand, which absorbs the lower-order terms $1 + \nu t^{1/2}/L(t)$ of that bound. A
good expansion states the partial-summation inequality with its boundary terms and the absorption
of those terms on the interval.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>, proof of
  Proposition 4.3, p. 1521, last display. Publisher's offprint:
  <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
