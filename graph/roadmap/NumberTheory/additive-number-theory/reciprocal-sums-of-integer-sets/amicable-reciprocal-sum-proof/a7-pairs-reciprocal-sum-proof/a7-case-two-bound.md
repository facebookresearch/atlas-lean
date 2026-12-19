# Case (2) bound for $\mathcal A_7$

Use the notation and hypotheses of [the three cases for $\mathcal A_7$](a7-case-split.md), with
$L_k$, $M_k$ and $u_k$ as there. For real $x$ and $y \ge 2$, let $S_{\mathrm{odd}}(x, y)$ be the sum
of $1/n$ over the odd integers $n > x$ whose prime factors are all at most $y$, and let
$S_{\mathrm{even,\,no\,3}}(x, y)$ be the same sum over the even such $n$ not divisible by $3$. Put
$a(k) = (k-1)/(4 \log(k-1)) - 1$.

Fix an integer $k$. Let $\Sigma^{(2)}_{\mathrm{odd}}(k)$ and $\Sigma^{(2)}_{\mathrm{even}}(k)$ be the
sums of $1/n$ over the odd and the even members $n$ of $\mathcal A_7$ with $e^{k-1} < n < e^k$ that
satisfy those hypotheses and lie in case 2 ($q \le 10^7 M_k^{1/u_k}$ and $m > e^{k/2}$). Then

$$
\Sigma^{(2)}_{\mathrm{odd}}(k) \le \Bigl(\frac{1}{a(k)} + \frac{1}{2a(k)^2}\Bigr)
S_{\mathrm{odd}}\bigl(e^{k/2}, 10^7 M_k^{1/u_k}\bigr),
$$

$$
\Sigma^{(2)}_{\mathrm{even}}(k) \le \Bigl(\frac{1}{a(k)} + \frac{1}{2a(k)^2}\Bigr)
S_{\mathrm{even,\,no\,3}}\bigl(e^{k/2}, 10^7 M_k^{1/u_k}\bigr).
$$

## Depends on

- [Three cases for the members of $\mathcal A_7$](a7-case-split.md)

## Proof depends on

- [Three cases for the members of $\mathcal A_7$](a7-case-split.md)

## Expansion

This node is still to be broken down. Writing $n = pm$, Nguyen and Pomerance use
$p > n^{1/(4 \log\log n)} > e^{(k-1)/(4 \log(k-1))}$ (shown at the end of their §3.3, p. 1512), so
that only $m$ with $e^k/m \ge e^{(k-1)/(4 \log(k-1))}$ contribute, and bound the sum of $1/p$ over
the primes $p$ in $(e^{k-1}/m, e^k/m)$ by their Lemma 2.6 (p. 1506), whose first assertion is
Theorem 5 of Rosser and Schoenfeld (their reference [18]). The even case also uses the result of Lee
(their reference [11]), recorded in their Remark 3.1 (p. 1509), that no member of an even amicable
pair is divisible by $3$. Both are cited inputs still to be stated.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>, proof of
  Proposition 4.4, second case, p. 1522, with Lemma 2.6, p. 1506, Remark 2.1 (notation), p. 1508,
  Remark 3.1, p. 1509, and the end of §3.3, p. 1512. Publisher's offprint:
  <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
