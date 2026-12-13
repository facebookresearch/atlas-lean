# Multipliers for the partner of an amicable number

For an integer $k \ge 10$ let $\mu_k$ be the product of $p/(p-1)$ over the first
$\lfloor 4 \log k \rfloor$ odd primes $p$, where $\log$ is the natural logarithm. Then $\mu_k > 3$.

Let $n$ be an [amicable number](../../../../arithmetic-functions/perfect-numbers/amicable-numbers.md)
with partner $n' = s(n)$, where $n$ and $n'$ are both even or both odd, let $\omega(m)$ be the number of
distinct prime factors of $m$, and let $k \ge 10$ be an integer with $e^{k-1} < n < e^k$. If $n' > n$,
or if $n' < n$ and $\omega(n') \le 4 \log\log n'$, then

$$
\frac{1}{n} + \frac{1}{n'} < \frac{\mu_k}{n}.
$$

## Depends on

- [Amicable numbers](../../../../arithmetic-functions/perfect-numbers/amicable-numbers.md)

## Proof depends on

- [Bounds for $\sigma(n)/n$ over primes avoiding $p_j$](../../../../zeta-l-functions/riemann-zeta/robin-s-inequality/sigma-div-lt-totient-ratio-le-prod-prime.md)

If $n' > n$, the left side is less than $2/n$. If $n' < n$ and both are even, then
$s(n) \ge 1 + n/2$, so $n' > n/2$ and the left side is less than $3/n$. If $n' < n$ and both are odd,
then $\omega(n') \le 4 \log\log n' < 4 \log\log n < 4 \log k$, so $\omega(n') \le \lfloor 4 \log k \rfloor$.
The linked bound with $j = 1$ (prime factors avoiding $2$) gives $\sigma(n')/n'$ less than the product of
$p/(p-1)$ over the first $\omega(n')$ odd primes, which is at most $\mu_k$. Hence
$n + n' = \sigma(n') < \mu_k n'$, that is, $1/n' < (\mu_k - 1)/n$. With $\mu_k > 3$ this gives the
bound in every case. The inequality $\mu_k > 3$ for $k \ge 10$ is a finite check: $\mu_k$ does not
decrease with $k$, and at $k = 10$ it is the product over the nine odd primes up to $29$.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>, proof of
  Proposition 3.2, p. 1510: the bounds $2/n$, (3.2) and (3.3), and the remark that $\mu_k > 3$ for
  $k \ge 10$, so that (3.3) holds in all cases; restated in §3.2, p. 1511. Publisher's offprint:
  <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
