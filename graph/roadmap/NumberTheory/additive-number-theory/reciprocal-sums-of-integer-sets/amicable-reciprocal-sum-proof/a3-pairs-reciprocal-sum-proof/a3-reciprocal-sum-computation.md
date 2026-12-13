# The numerical sum for the amicable pairs in $\mathcal A_3$

For an integer $k \ge 1$ let $\mu_k$ be the product of $q/(q - 1)$ over the first $4 \log k$ odd primes $q$, and put

$$
x_k = (\mu_k - 1)\, e^{\,2k - 0.5k / \log\log((\mu_k - 1)e^k)}.
$$

Then

$$
\sum_{k \ge 299} \frac{(4 + 2 \log x_k)\sqrt{x_k}}{e^{k-1}} < 0.349.
$$

## Depends on

This node has no prerequisites.

## Expansion

This node is still to be broken down. A good expansion states and links:

- the computation of $\mu_k$ and of the terms for $299 \le k \le 5000$;
- for $k > 5000$, the bound $\mu_k < 1.3 \log(1 + 4 \log k)$, Nguyen and Pomerance's (3.4), which they verify directly for
  $5000 < k \le 20\,000$ and derive beyond from estimates of Rosser and Schoenfeld (their reference [18], *Approximate
  formulas for some functions of prime numbers*, Illinois J. Math. 6 (1962), 64–94, (3.11) and (3.30)); main has
  [explicit bounds for the $k$-th prime](../../../../zeta-l-functions/riemann-zeta/robin-s-inequality/nth-prime-bounds.md)
  and [an explicit Mertens product bound](../../../../distribution-of-primes/prime-number-theorem/explicit-bounds-for-the-prime-counting-function/prod-one-sub-inv-prime-bounds.md)
  for large $x$, but no page states (3.4);
- the tail sum for $k > 5000$ with that bound.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>: the last sentence of the proof of
  Proposition 3.4, p. 1513 (the sum over $k \ge 299$ is at most $0.349$), with $x_k$ the bound for $m m'$ that the display
  before (3.8) gives for $e^{k-1} < n < e^k$ and $n' < (\mu_k - 1)n$, p. 1513, and $\mu_k$ and (3.4) from the proof of
  Proposition 3.2, p. 1510. Publisher's offprint:
  <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
