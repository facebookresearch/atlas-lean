# Computed sums for case (2) of $\mathcal A_7$

For an integer $k$ let $L_k = \exp(\sqrt{k}/5)$, $M_k = e^{(k-1)/4}/L_k$, $u_k = k^{1/4}$ and
$X_k = 10^7 M_k^{1/u_k}$, as in [the three cases for $\mathcal A_7$](a7-case-split.md). For real $x$
and $y \ge 2$, let $S(x, y)$ be the sum of $1/n$ over the integers $n > x$ whose prime factors are
all at most $y$, let $S_{\mathrm{odd}}(x, y)$ be the same sum over the odd such $n$, and let
$S_{\mathrm{even,\,no\,3}}(x, y)$ be the same sum over the even such $n$ not divisible by $3$. Put
$a(k) = (k-1)/(4 \log(k-1)) - 1$ and $d_k = 1/a(k) + 1/(2a(k)^2)$. Then

$$
\sum_{k=1500}^{5000} 2.5\, d_k\, S_{\mathrm{odd}}(e^{k/2}, X_k) < 4 \times 10^{-8}, \qquad
\sum_{k=750}^{5000} 3\, d_k\, S_{\mathrm{even,\,no\,3}}(e^{k/2}, X_k) < 0.0005,
$$

$$
\sum_{k > 5000} 1.3 \log(1 + 4 \log k)\, d_k\, S(e^{k/2}, X_k) < 8 \times 10^{-15}.
$$

## Depends on

- [Three cases for the members of $\mathcal A_7$](a7-case-split.md)

## Proof depends on

- [Refined bound for reciprocal sums of smooth numbers](../refined-smooth-reciprocal-tail-bound.md)
- [Nguyen–Pomerance bound for reciprocal sums of smooth numbers](../../../../primes-primality/primality-tests-pseudoprimes/even-pseudoprimes/smooth-reciprocal-tail-lt-nguyen-pomeran.md)

## Expansion

This node is still to be broken down. Nguyen and Pomerance obtain these numbers by computation. For
$k \le 5000$ they use their Lemma 2.9 with Remark 2.1 and $y_0 = e^{10}$ (pp. 1507–1508); the
estimate of Remark 2.1 for the sum over the primes uses $\theta(t) < (1 + \varepsilon) t$ with
$\varepsilon = 2.3 \times 10^{-8}$, from Büthe (their references [4] and [5]; their (2.5),
p. 1508), a cited input still to be stated, and the parity factors of Remark 2.1 are stated there
without a printed argument. For $k > 5000$ they use their Lemma 2.10, whose hypotheses $u \ge 3$
and $\log(u \log u)/\log y \le 1/3$, for $x = e^{k/2}$, $y = X_k$ and $u = \log x/\log y$, are still
to be verified.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>, proof of
  Proposition 4.4, second case, p. 1522 (the three computed estimates, with multipliers $2.5$, $3$
  and $1.3 \log(1 + 4 \log k)$), with Lemmas 2.9 and 2.10 and Remark 2.1, pp. 1507–1508.
  Publisher's offprint: <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
