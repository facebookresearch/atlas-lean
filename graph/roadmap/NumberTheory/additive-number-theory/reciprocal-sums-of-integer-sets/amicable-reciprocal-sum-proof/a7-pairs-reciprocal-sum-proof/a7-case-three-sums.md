# Computed sums for case (3) of $\mathcal A_7$

For an integer $k$ let $L_k = \exp(\sqrt{k}/5)$, $M_k = e^{(k-1)/4}/L_k$, $u_k = k^{1/4}$ and
$X_k = 10^7 M_k^{1/u_k}$, as in [the three cases for $\mathcal A_7$](a7-case-split.md). For real $x$
and $y \ge 2$, let $S_{\mathrm{even}}(x, y)$ be the sum of $1/n$ over the even integers $n > x$ whose
prime factors are all at most $y$. For $c > 0$ put

$$
E_k(c) = \Bigl(c + \frac{4 X_k}{e^{k-1}}\Bigr) \frac{X_k + 1}{X_k}\, S_{\mathrm{even}}(X_k, 100 L_k).
$$

Then

$$
\sum_{k=750}^{5000} 3\, E_k\bigl(\tfrac{1}{3}\bigr) < 7.1773, \qquad
\sum_{k=1500}^{5000} 2.5\, E_k\bigl(\tfrac{1}{2}\bigr) < 0.9149, \qquad
\sum_{k \ge 5001} 1.3 \log(1 + 4 \log k)\, E_k\bigl(\tfrac{1}{2}\bigr) < 0.0254.
$$

## Depends on

- [Three cases for the members of $\mathcal A_7$](a7-case-split.md)

## Proof depends on

- [Rankin's bound for reciprocal sums of smooth numbers](../../../../primes-primality/primality-tests-pseudoprimes/even-pseudoprimes/smooth-reciprocal-tail-le-rpow-mul-smoot.md)
- [Nguyen–Pomerance bound for reciprocal sums of smooth numbers](../../../../primes-primality/primality-tests-pseudoprimes/even-pseudoprimes/smooth-reciprocal-tail-lt-nguyen-pomeran.md)

## Expansion

This node is still to be broken down. Nguyen and Pomerance obtain these numbers by computation. For
$k \le 5000$ they use their Lemma 2.9 with $x = X_k$, $y = 100 L_k$ and
$s = \log(2u \log u)/\log y$ (p. 1523); the factor for even summands is that of their Remark 2.1
(p. 1508), stated there without a printed argument. For $k \ge 5001$ they use their Lemma 2.10,
whose hypotheses $u \ge 3$ and $\log(u \log u)/\log y \le 1/3$, for $x = X_k$, $y = 100 L_k$ and
$u = \log x/\log y$, are still to be verified.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>, proof of
  Proposition 4.4, case (3), p. 1523 (the three computed estimates, with multipliers $3$, $2.5$ and
  $1.3 \log(1 + 4 \log k)$), with Lemmas 2.9 and 2.10 and Remark 2.1, pp. 1507–1508. Publisher's
  offprint: <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
