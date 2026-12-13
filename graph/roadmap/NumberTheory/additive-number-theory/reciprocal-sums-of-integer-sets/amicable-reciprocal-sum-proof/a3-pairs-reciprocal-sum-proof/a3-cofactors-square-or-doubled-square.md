# The cofactors of an amicable pair in $\mathcal A_3$ are squares or doubled squares

Let $n, n'$ be an amicable pair, with the notation of
[the Nguyen–Pomerance subfamilies](../nguyen-pomerance-subfamilies.md), such that neither $n$ nor $n'$ lies in
$\mathcal A_0 \cup \mathcal A_1 \cup \mathcal A_2$ and at least one of them is greater than $e^{300}$. Write $n = pm$ and
$n' = p'm'$ with $p = P(n)$ and $p' = P(n')$. Then $p \nmid m$ and $p' \nmid m'$, and $\sigma(n) = \sigma(n')$ is even.
If moreover $4 \nmid \sigma(n)$, then each of $m$ and $m'$ is a square or twice a square.

## Depends on

- [The Nguyen–Pomerance subfamilies of the amicable numbers](../nguyen-pomerance-subfamilies.md), for $\mathcal A_0$, $\mathcal A_1$, $\mathcal A_2$, $P$, $\omega$ and $L$
- [Amicable numbers](../../../../arithmetic-functions/perfect-numbers/amicable-numbers.md), for amicable pairs and $\sigma$

## Proof depends on

This node has no prerequisites.

The proof: Nguyen and Pomerance show that a number $n \ge 20$ with $\omega(n) \le 4 \log\log n$ and no proper prime power
divisor greater than $\tfrac12 L(n)$ has $P(n) \ge n^{1/(4 \log\log n)}$ and $P(n)^2 \nmid n$, since the largest prime power
dividing $n$ is at least $n^{1/\omega(n)}$, and they apply this to the members of an amicable pair outside
$\mathcal A_0 \cup \mathcal A_1 \cup \mathcal A_2$; this gives $p \nmid m$ and $p' \nmid m'$. A power of $2$ is not amicable, so
$p$ is odd and $\sigma(n) = (p + 1)\sigma(m)$ is even.
If $4 \nmid \sigma(n)$, then $\sigma(m)$ is odd. Since $\sigma$ is multiplicative, $\sigma(2^a)$ is odd for every $a$, and for
an odd prime $q$ the sum $\sigma(q^a) = 1 + q + \dots + q^a$ is odd exactly when $a$ is even, $\sigma(m)$ is odd exactly when
every odd prime divides $m$ to an even power, that is, when $m$ is a square or twice a square. The same holds for $m'$, as
$\sigma(n') = \sigma(n)$.

## Expansion

This node is still to be broken down. The step $p' \nmid m'$ uses the hypothesis that $n'$ has no proper prime power divisor
greater than $\tfrac12 L(n')$ (Nguyen and Pomerance, the last paragraph of §3.3, p. 1512). The paper places $n'$ only above
$e^{298}$ there and does not derive this hypothesis for $n'$ from $n' \notin \mathcal A_2$; a justification is wanted.

## Remarks

- A related parity statement for a different divisor sum: [the parity of the biunitary divisor sum](../../../../arithmetic-functions/perfect-numbers/biunitary-triperfect-numbers/odd-sigma-biunitary-iff.md).

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>: the last paragraph of §3.3, p. 1512
  (the largest prime of each member appears to the first power, from the bounds on $\omega$ and on proper prime powers), and
  the first sentences of the proof of Proposition 3.4, p. 1513 (the divisor sums are even, and when they are not divisible
  by $4$ the cofactors are squares or doubled squares). Publisher's offprint:
  <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
