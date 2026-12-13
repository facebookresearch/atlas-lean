# Tail of the reciprocal squares of the primes

For every real number $x > 1$,

$$
\sum_{p > x} \frac{1}{p^2} < \frac{1}{x \log x},
$$

where $p$ runs over the primes greater than $x$ and $\log$ is the natural logarithm.

## Depends on

All terminology is defined in the statement.

## Proof depends on

- [Tail of the reciprocal squares of the primes up to $10^4$](prime-square-reciprocal-tail-small-x.md), for $1 < x \le 10^4$

The Chebyshev-function bounds are specified under Expansion.

## Expansion

This node is still to be broken down. For larger $x$ they write the sum by partial summation in
terms of the Chebyshev function
$\theta(t) = \sum_{p \le t} \log p$ and use their bounds (2.2), $t - 2\sqrt{t} < \theta(t) < t$ for
$1423 \le t \le 10^{19}$ and $\lvert \theta(t) - t \rvert < t/(\log t)^3$ for $t \ge 89\,967\,803$,
which they take from Büthe and from Dusart (their references [5] and [7]). A good expansion states
these two bounds and the partial-summation step.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>, Lemma 2.7 and its
  proof, pp. 1506–1507. Publisher's offprint: <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
