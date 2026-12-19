# The product of the cofactors of a large amicable pair

Let $n, n'$ be an amicable pair, with the notation of
[the Nguyen–Pomerance subfamilies](../nguyen-pomerance-subfamilies.md), such that neither $n$ nor $n'$ lies in
$\mathcal A_0 \cup \mathcal A_1 \cup \mathcal A_2$, and write $n = pm$ and $n' = p'm'$ with $p = P(n)$ and $p' = P(n')$. Then

$$
m m' = \frac{n n'}{p p'} < n^{1 - 1/(4 \log\log n)} \, n'^{\,1 - 1/(4 \log\log n')}.
$$

## Depends on

- [The Nguyen–Pomerance subfamilies of the amicable numbers](../nguyen-pomerance-subfamilies.md), for $\mathcal A_0$, $\mathcal A_1$, $\mathcal A_2$, $P$ and $\omega$

## Proof depends on

This node has no prerequisites.

The proof: for the members of such a pair, Nguyen and Pomerance have $P(n) \ge n^{1/(4 \log\log n)}$ and
$P(n') \ge n'^{\,1/(4 \log\log n')}$ (from $\omega \le 4 \log\log$ and the largest prime power being at least $n^{1/\omega(n)}$);
dividing $n n'$ by $p p'$ gives the bound.

## Expansion

This node is still to be broken down. The lower bound for the largest prime factor uses the hypothesis that $n$ has no
proper prime power divisor greater than $\tfrac12 L(n)$ (Nguyen and Pomerance, the last paragraph of §3.3, p. 1512). For
$e^{300} < n < e^{750}$ the paper does not derive this hypothesis from $n \notin \mathcal A_2$, whose prime-power clauses start
at $e^{750}$ and $e^{1500}$; a justification is wanted.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>: the last paragraph of §3.3, p. 1512
  (the lower bound for the largest prime factor), and the displayed inequality in the proof of Proposition 3.4, p. 1513.
  Publisher's offprint: <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
