# Amicable numbers in case (3) of $\mathcal A_2$ (Nguyen–Pomerance, Proposition 3.3)

Let $\mathcal A_2$ be as in [the Nguyen–Pomerance subfamilies](../nguyen-pomerance-subfamilies.md), and let
$\mathcal A_2^{(3)}$ be the set of $n \in \mathcal A_2$ with $n > e^{300}$ and $P(n)^2 \mid n$, where $P(n)$ is
the largest prime factor of $n$. The sum of $1/n$ over the amicable numbers $n$ such that $n$ or $n'$ lies
in $\mathcal A_2^{(3)}$ is less than $0.6781 + 10^{-29}$.

## Depends on

- [The Nguyen–Pomerance subfamilies of the amicable numbers](../nguyen-pomerance-subfamilies.md)

## Proof depends on

- [Tail of the reciprocals of the proper prime powers](proper-prime-power-reciprocal-tail.md)
- [Counting the proper prime powers](proper-prime-power-count.md)

The other inputs and computations are specified under Expansion.

## Expansion

This node is still to be broken down. Nguyen and Pomerance note that for an amicable $n > e^{300}$ with
$n, n' \notin \mathcal A_1$ the partner satisfies $n' > e^{298}$, a step they state without argument. Since
$\omega(n) \le 4 \log\log n$, the largest prime power $p^a$ dividing $n$ exceeds $n^{1/(4 \log\log n)}$; if
$a = 1$ then $p = P(n)$ and $n$ is not in this case, and if $a > 1$ the linked tail and count bound the sum
by a computed sum less than $0.6781$ over $299 \le k \le 5000$, with the multiplier $\mu_k$ of their §3.2
(pp. 1510–1511), and by a computed sum less than $10^{-29}$ over $k > 5000$, with the multiplier
$1.3 \log(1 + 4 \log k)$ of their (3.4) (p. 1510), which rests beyond $k = 20\,000$ on estimates of Rosser
and Schoenfeld (their reference [18]), a cited input. A good expansion gives an argument for
$n' > e^{298}$, states the multiplier bound (3.4) and the computations.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>, Proposition 3.3,
  case (3), and its proof, p. 1512, with (3.4), p. 1510, and §3.2, pp. 1510–1511. Publisher's
  offprint: <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
