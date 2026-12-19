# A prime factor congruent to $-1$ modulo $q$

Let $k \ge 750$ be an integer and $n$ an [amicable number](../../../../arithmetic-functions/perfect-numbers/amicable-numbers.md)
with $e^{k-1} < n < e^k$ and partner $n' = s(n)$, where either $n$ is even, or $n$ is odd with
$n > e^{1500}$ and $s(n)/n \le 1.5$ when $n < e^{5000}$. Suppose that $n$ is not in the set
$\mathcal A_2$ of [the Nguyen–Pomerance subfamilies](../nguyen-pomerance-subfamilies.md), and that a
prime $q > 31 L'_k$ divides $\gcd(n, n')$, with $L'_k$ the [threshold](threshold-l-prime-k.md). Then
there is a prime $r$ with $r \,\|\, n$ and $r \equiv -1 \pmod q$; in particular $r \ge 2q - 1$.

Since $q$ divides $n$ and $n' = \sigma(n) - n$, it divides $\sigma(n)$, so some prime power
$r^a \,\|\, n$ has $q \mid \sigma(r^a)$. Then $r^a > \sigma(r^a)/2 > q/2$, so
$r^a > 15.5\, L'_k > 15\, L_k$ for $k \ge 750$, where $L_k = L(e^k)$ with $L$ as in the subfamilies
page. Since $n \notin \mathcal A_2$, the prime power $r^a$ is not proper, so $a = 1$ and $q \mid r + 1$.

## Depends on

- [The Nguyen–Pomerance subfamilies of the amicable numbers](../nguyen-pomerance-subfamilies.md)
- [The threshold $L'_k$ for large amicable numbers](threshold-l-prime-k.md)

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>, proof of
  Proposition 4.1, p. 1517, first paragraph (with the setting of §4, p. 1516, and $L_k$ from §3.3,
  p. 1511). Publisher's offprint:
  <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
