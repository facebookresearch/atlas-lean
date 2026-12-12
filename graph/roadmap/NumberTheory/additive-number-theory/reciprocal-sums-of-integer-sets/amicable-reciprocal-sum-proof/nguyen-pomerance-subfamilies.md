# The Nguyen–Pomerance subfamilies of the amicable numbers

For an [amicable number](../../../arithmetic-functions/perfect-numbers/amicable-numbers.md) $n$, write
$n' = s(n)$ for its partner, $h(n) = \sigma(n)/n$, $\omega(n)$ for the number of distinct prime
factors of $n$, and $P(n)$ for the largest prime factor of $n$, with $P(1) = 0$. Put $p = P(n)$,
$m = n/p$, $p' = P(n')$ and $m' = n'/p'$. A *proper prime power* is $q^a$ with $q$ prime and
$a \ge 2$. Logarithms are natural, and

$$
L(x) = \exp\Bigl(\sqrt{\lceil \log x \rceil}\,/\,5\Bigr).
$$

The sets $\mathcal A_0, \ldots, \mathcal A_7$ of amicable numbers are defined in turn:

- $\mathcal A_0$: the amicable $n$ such that $n < 10^{14}$, or $n$ belongs to a pair of opposite
  parity, or $10^{14} < n < e^{300}$ and $4 \nmid \sigma(n)$;
- $\mathcal A_1$: the amicable $n \notin \mathcal A_0$ with $\omega(n) > 4 \log\log n$;
- $\mathcal A_2$: the amicable $n \notin \mathcal A_0 \cup \mathcal A_1$ such that either $n > e^{750}$,
  $n$ is even and $n$ is divisible by a proper prime power greater than $15 L(n)$; or $n > e^{1500}$,
  $n$ is odd, $s(n)/n \le 1.5$ when $n < e^{5000}$, and $n$ is divisible by a proper prime power
  greater than $15 L(n)$; or $n > e^{300}$ and $P(n)^2 \mid n$;
- $\mathcal A_3$: the amicable $n$ such that neither $n$ nor $n'$ lies in
  $\mathcal A_0 \cup \mathcal A_1 \cup \mathcal A_2$, and $4 \nmid \sigma(n)$;
- $\mathcal A_4$: the amicable $n$ such that neither $n$ nor $n'$ lies in $\mathcal A_j$ for $j < 4$,
  and $\gcd(n, s(n))$ is divisible by a prime greater than $31 L(n)$;
- $\mathcal A_5$: the amicable $n$ such that neither $n$ nor $n'$ lies in $\mathcal A_j$ for $j < 5$,
  and $m m' \le n / (10 L(n))$;
- $\mathcal A_6$: the amicable $n$ such that neither $n$ nor $n'$ lies in $\mathcal A_j$ for $j < 6$,
  and $p > n^{3/4} L(n)$;
- $\mathcal A_7$: the amicable $n$ such that neither $n$ nor $n'$ lies in $\mathcal A_j$ for $j < 7$,
  and $P(\sigma(m)) \le 100 L(n)$.

## Depends on

- [Amicable numbers](../../../arithmetic-functions/perfect-numbers/amicable-numbers.md)

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>: Proposition 3.1,
  p. 1509 ($\mathcal A_0$); Proposition 3.2, p. 1510 ($\mathcal A_1$); §3.3 and Proposition 3.3,
  p. 1511 ($L$ and $\mathcal A_2$); the end of §3.3, p. 1512 (the notation $n = pm$ with $p = P(n)$);
  Proposition 3.4, p. 1513 ($\mathcal A_3$); Propositions 4.1 and 4.2, pp. 1516–1517
  ($\mathcal A_4$, $\mathcal A_5$); Propositions 4.3 and 4.4, pp. 1520–1521 ($\mathcal A_6$,
  $\mathcal A_7$); Proposition 3.5, proof, p. 1514 ($h$). Publisher's offprint:
  <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
