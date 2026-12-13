# Three cases for the members of $\mathcal A_7$

Use the notation of [the Nguyen–Pomerance subfamilies](../nguyen-pomerance-subfamilies.md): for an
amicable number $n$, $p = P(n)$ is its largest prime factor, $m = n/p$, and
$L(x) = \exp\bigl(\sqrt{\lceil \log x \rceil}/5\bigr)$. For an integer $k$ put $L_k = L(e^k)$,
$M_k = e^{(k-1)/4}/L_k$ and $u_k = k^{1/4}$.

Let $n \in \mathcal A_7$ with $e^{k-1} < n < e^k$ for an integer $k$, where $n > e^{750}$ if $n$ is
even, and $n > e^{1500}$, with $s(n)/n \le 1.5$ when $n < e^{5000}$, if $n$ is odd. Let $q = P(m)$.
Then $m > M_k$, and $n$ satisfies at least one of the following:

1. $q \le 10^7 M_k^{1/u_k}$ and $m < e^{k/2}$;
2. $q \le 10^7 M_k^{1/u_k}$ and $m > e^{k/2}$;
3. $q > 10^7 M_k^{1/u_k}$ and $P(q + 1) \le 100 L_k$.

## Depends on

- [The Nguyen–Pomerance subfamilies of the amicable numbers](../nguyen-pomerance-subfamilies.md)

## Proof depends on

None.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>, proof of
  Proposition 4.4, first paragraph, p. 1522: $m > M_k$ because $n \notin \mathcal A_6$, and outside
  the three cases $q$ exceeds $15 L_k$, so $q \parallel m$ because $n \notin \mathcal A_2$, whence
  $P(\sigma(m)) \ge P(q + 1) > 100 L_k$ and $n \notin \mathcal A_7$. Publisher's offprint:
  <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
