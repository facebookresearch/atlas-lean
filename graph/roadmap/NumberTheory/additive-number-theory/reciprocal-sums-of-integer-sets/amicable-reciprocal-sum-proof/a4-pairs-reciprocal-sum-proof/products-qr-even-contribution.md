# Products $qr$ with $r \ge 4q - 1$: the even contribution

Let $k \ge 750$ be an integer and $L'_k$ the [threshold](threshold-l-prime-k.md). The reciprocal sum of
the integers $qr < e^k$ with $q > 31 L'_k$ prime, $r$ prime, $r \equiv -1 \pmod q$ and $r \ge 4q - 1$ is
at most

$$
\sum_{q > 31 L'_k} \frac{2 \log(k - \log(31 L'_k))}{q (q - 1)}
< \frac{2 \log(k - \log(31 L'_k))}{(31 L'_k - 1) \log(31 L'_k - 1)},
$$

and one half of the right-hand side, summed over $k \ge 750$, is less than $0.0308$. Nguyen and
Pomerance count this as the contribution of these products to the reciprocal sum of the even
amicable numbers in $\mathcal A_4$.

## Depends on

- [The threshold $L'_k$ for large amicable numbers](threshold-l-prime-k.md)

## Proof depends on

- [Reciprocal sum of the primes in a residue class](../prime-reciprocals-in-a-residue-class.md)
- [Tail of the reciprocal squares of the primes](../prime-square-reciprocal-tail.md)

The steps the source leaves implicit are specified under Expansion.

## Expansion

This node is still to be broken down. Nguyen and Pomerance cite their Lemma 2.8 for the bound for each
$q$ and their Lemma 2.7 for the sum over $q$ without printing either step: which endpoints $A$ and $B$
enter the residue-class bound for the primes $r \equiv -1 \pmod q$ with $qr < e^k$, how the tail bound
for $\sum 1/p^2$ yields the bound for $\sum 1/(q(q-1))$, and why one half of the bound is the even
contribution. A good expansion states these three steps from a source that prints them.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>, proof of
  Proposition 4.1, p. 1517 (the case $r \ge 4q - 1$, the display and the value $0.0308$).
  Publisher's offprint: <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
