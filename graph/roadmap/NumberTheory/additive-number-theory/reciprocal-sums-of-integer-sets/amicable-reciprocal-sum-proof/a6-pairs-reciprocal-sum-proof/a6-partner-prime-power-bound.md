# Bounds on the partner of an $\mathcal A_6$ number

Use the notation of [the Nguyen–Pomerance subfamilies](../nguyen-pomerance-subfamilies.md): $n' = s(n)$,
$p = P(n)$, $m = n/p$, $p' = P(n')$, $m' = n'/p'$ and $L$. Let $\nu$ be one less than the multiplier of
the range: $\nu = 2$ for even pairs, $\nu = 1.5$ for odd pairs with $n < e^{5000}$, and
$\nu = 1.3 \log(1 + 4 \log k) - 1$ for odd pairs with $e^{k-1} < n < e^k$, $k > 5000$, so that
$n' < \nu n$. Then every $n \in \mathcal A_6$ in these ranges satisfies

$$
m < \frac{n^{1/4}}{L(n)}, \qquad m' > \frac{n^{3/4}}{10}, \qquad p' < 10\,\nu\, n^{1/4}.
$$

Following the proof of Nguyen and Pomerance: $p > n^{3/4} L(n)$ gives the bound on $m$; as
$n \notin \mathcal A_5$, $m m' > n/(10 L(n))$, which with the bound on $m$ gives the bound on $m'$; then
$p' = n'/m' < 10 n'/n^{3/4} < 10 \nu n^{1/4}$.

## Depends on

- [The Nguyen–Pomerance subfamilies of the amicable numbers](../nguyen-pomerance-subfamilies.md)

## Remarks

The values of $\nu$ come from the multipliers of Nguyen and Pomerance's §3.2 (p. 1511), with their
bound $\mu_k < 1.3 \log(1 + 4 \log k)$ for $k > 5000$ ((3.4), p. 1510).

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>, proof of
  Proposition 4.3, pp. 1520–1521 (first sentences), and §3.2, p. 1511. Publisher's offprint:
  <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
