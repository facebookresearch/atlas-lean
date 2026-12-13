# Case (3) bound for $\mathcal A_7$

Use the notation and hypotheses of [the three cases for $\mathcal A_7$](a7-case-split.md), with
$L_k$, $M_k$ and $u_k$ as there. For real $x$ and $y \ge 2$, let $S_{\mathrm{even}}(x, y)$ be the sum
of $1/n$ over the even integers $n > x$ whose prime factors are all at most $y$. Write
$X_k = 10^7 M_k^{1/u_k}$.

Fix an integer $k$. Let $\Sigma^{(3)}_{\mathrm{odd}}(k)$ and $\Sigma^{(3)}_{\mathrm{even}}(k)$ be the
sums of $1/n$ over the odd and the even members $n$ of $\mathcal A_7$ with $e^{k-1} < n < e^k$ that
satisfy those hypotheses and lie in case 3 ($q > X_k$ and $P(q + 1) \le 100 L_k$). Then

$$
\Sigma^{(3)}_{\mathrm{odd}}(k) < \Bigl(\frac{1}{2} + \frac{4 X_k}{e^{k-1}}\Bigr)
\frac{X_k + 1}{X_k}\, S_{\mathrm{even}}\bigl(X_k, 100 L_k\bigr),
$$

and the same holds for $\Sigma^{(3)}_{\mathrm{even}}(k)$ with $\frac{1}{3}$ in place of
$\frac{1}{2}$.

## Depends on

- [Three cases for the members of $\mathcal A_7$](a7-case-split.md)

## Proof depends on

- [Three cases for the members of $\mathcal A_7$](a7-case-split.md)

## Expansion

This node is still to be broken down. Nguyen and Pomerance write $l = n/q$, bound the sum of $1/l$
over $l$ in $(e^{k-1}/q, e^k/q)$ by their Corollary 2.1 (p. 1504, proved there from their
Lemma 2.1), and then keep only that $q$ is odd, so that $q + 1$ is even. In the even case $l$ is
even and prime to $3$, by the result of Lee (their reference [11]), recorded in their Remark 3.1
(p. 1509), that no member of an even amicable pair is divisible by $3$: a cited input still to be
stated.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>, proof of
  Proposition 4.4, case (3), p. 1523, with Corollary 2.1, p. 1504, Remark 2.1 (notation), p. 1508,
  and Remark 3.1, p. 1509. Publisher's offprint: <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
