# Amicable pairs with a member in $\mathcal A_1$

Let $\mathcal A_1$ be as in [the Nguyen–Pomerance subfamilies](nguyen-pomerance-subfamilies.md): the
amicable numbers $n \notin \mathcal A_0$ with $\omega(n) > 4 \log\log n$. The sum of $1/n$ over the
amicable numbers $n$ such that at least one of $n, n'$ is greater than $e^{100}$ and at least one of
$n, n'$ lies in $\mathcal A_1$ is less than $0.029$.

## Depends on

- [The Nguyen–Pomerance subfamilies of the amicable numbers](nguyen-pomerance-subfamilies.md)

## Proof depends on

- [Many prime factors: reciprocal sum over one exponential block](a1-pairs-reciprocal-sum-proof/many-prime-factors-block-reciprocal-sum.md)
- [Multipliers for the partner of an amicable number](a1-pairs-reciprocal-sum-proof/amicable-partner-multipliers.md)
- [Growth of the odd-prime multiplier](a1-pairs-reciprocal-sum-proof/odd-multiplier-growth-bound.md)
- [The $\mathcal A_1$ block sum up to $k = 5000$](a1-pairs-reciprocal-sum-proof/a1-block-sum-to-5000.md)
- [The $\mathcal A_1$ block sum beyond $k = 5000$](a1-pairs-reciprocal-sum-proof/a1-block-sum-beyond-5000.md)

Following Nguyen and Pomerance (p. 1510): if a member of a pair exceeds $e^{100}$, then both members
exceed $e^{97}$, by the Rosser–Schoenfeld step under Expansion. A pair counted here has a member in
$\mathcal A_1$, which is not in $\mathcal A_0$, so its two members have the same parity. In each such
pair choose a member $m$ with $\omega(m) > 4 \log\log m$, the smaller one if both qualify; then its
partner $m'$ satisfies $m' > m$, or $m' < m$ and $\omega(m') \le 4 \log\log m'$. With
$e^{k-1} < m < e^k$, so $k \ge 98$, the multiplier page gives $1/m + 1/m' < \mu_k / m$, and
$\omega(m) > 4 \log(k-1)$. Distinct pairs give distinct $m$, so by the block page the sum is less than
$\frac{1}{24} \sum_{k \ge 98} \mu_k (4+k)^4 / (k-1)^{4 \log 4}$. The terms with $k \le 5000$ add to less
than $0.0249$; for $k > 5000$, the growth bound for $\mu_k$ and the second computed sum give less than
$0.0036$. The total is less than $0.0285 < 0.029$.

## Expansion

This node is still to be broken down. The step from $e^{100}$ to $e^{97}$ is Theorem 15 of Rosser and
Schoenfeld (Nguyen and Pomerance's reference [18]), which they apply in the form: if
$s(n) > e^{100}$, then $n > e^{97}$. A good expansion states that bound from a source, or proves it.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>, Proposition 3.2
  and its proof, p. 1510, with Lemma 2.5, pp. 1505–1506. Publisher's offprint:
  <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
