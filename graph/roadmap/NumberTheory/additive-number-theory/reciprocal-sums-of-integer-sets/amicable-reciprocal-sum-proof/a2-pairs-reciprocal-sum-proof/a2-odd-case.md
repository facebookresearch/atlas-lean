# Odd amicable numbers in case (2) of $\mathcal A_2$ (Nguyen–Pomerance, Proposition 3.3)

Let $\mathcal A_2$ be as in [the Nguyen–Pomerance subfamilies](../nguyen-pomerance-subfamilies.md), and let
$\mathcal A_2^{(2)}$ be the set of $n \in \mathcal A_2$ with $n > e^{1500}$, $n$ odd, $s(n)/n \le 1.5$ when
$n < e^{5000}$, and $n$ divisible by a proper prime power greater than $15 L(n)$. The sum of $1/n$ over the
amicable numbers $n$ such that $n$ or $n'$ lies in $\mathcal A_2^{(2)}$ is less than $1.1306$.

## Depends on

- [The Nguyen–Pomerance subfamilies of the amicable numbers](../nguyen-pomerance-subfamilies.md)

## Proof depends on

- [Reciprocal sums of multiples coprime to a modulus in a block](coprime-divisible-reciprocal-sum-in-a-block.md)
- [Reciprocal sum of the odd proper prime powers](odd-proper-prime-power-reciprocal-sum.md)
- [Tail of the reciprocals of the proper prime powers](proper-prime-power-reciprocal-tail.md)
- [Counting the proper prime powers](proper-prime-power-count.md)

The other inputs and computations are specified under Expansion.

## Expansion

This node is still to be broken down. Nguyen and Pomerance bound the odd amicable numbers in each
interval $(e^{k-1}, e^k)$ by the reciprocal sum of the odd numbers divisible by a member of
$\mathcal S_k = \mathcal S \cap (15 L_k, e^k)$, $\mathcal S = \{p^a : p \ge 5,\ a \ge 2\}$, using their
Lemma 2.2 (p. 1504), the linked Lemma 2.3 and the linked count. Below $e^{5000}$ they take the odd
multiplier $2.5$ (§3.2, p. 1511), and find the sum less than $0.9949$ for $1500 \le k \le 5000$. Beyond
$k = 5000$ they use the multiplier $1.3 \log(1 + 4 \log k)$ of their (3.4) (p. 1510), which they verify
directly for $5000 < k \le 20\,000$ and derive beyond from estimates of Rosser and Schoenfeld (their
reference [18]), a cited input; they find the contribution up to $e^{10\,000}$ less than $0.0786$ and,
using the linked tail beyond $e^{10\,000}$, less than $0.1198$. The correction for the powers of $3$ is less
than $0.0159$. A good expansion states Lemma 2.2, the multiplier bound (3.4) and the computations.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>, Proposition 3.3,
  case (2), and its proof, pp. 1511–1512, with (3.4), p. 1510, and §3.2, p. 1511. Publisher's offprint:
  <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
