# Even amicable numbers in case (1) of $\mathcal A_2$ (Nguyen–Pomerance, Proposition 3.3)

Let $\mathcal A_2$ be as in [the Nguyen–Pomerance subfamilies](../nguyen-pomerance-subfamilies.md), and let
$\mathcal A_2^{(1)}$ be the set of $n \in \mathcal A_2$ with $n > e^{750}$, $n$ even and $n$ divisible by a
proper prime power greater than $15 L(n)$. The sum of $1/n$ over the amicable numbers $n$ such that $n$ or
$n'$ lies in $\mathcal A_2^{(1)}$ is less than $2.6906$.

## Depends on

- [The Nguyen–Pomerance subfamilies of the amicable numbers](../nguyen-pomerance-subfamilies.md)

## Proof depends on

- [Reciprocal sums of multiples coprime to a modulus in a block](coprime-divisible-reciprocal-sum-in-a-block.md)
- [Reciprocal sum of the odd proper prime powers](odd-proper-prime-power-reciprocal-sum.md)
- [Tail of the reciprocals of the proper prime powers](proper-prime-power-reciprocal-tail.md)
- [Counting the proper prime powers](proper-prime-power-count.md)

The other inputs and computations are specified under Expansion.

## Expansion

This node is still to be broken down. Nguyen and Pomerance bound the even amicable numbers in each
interval $(e^{k-1}, e^k)$ by the reciprocal sum of the numbers coprime to $3$ divisible by twice a member
of $\mathcal S_k = \mathcal S \cap (15 L_k, e^k)$, $\mathcal S = \{p^a : p \ge 5,\ a \ge 2\}$, using their
Lemma 2.2 (p. 1504), the linked Lemma 2.3 and the linked count, and the multiplier $3$ of their (3.2)
(§3.2, pp. 1510–1511). They use the result of Lee, their reference [11], that no member of an even–even
amicable pair is divisible by $3$ (their Remark 3.1, p. 1509), a cited input. The computed sums are less
than $2.4581$ for $750 \le k \le 10\,000$, less than $0.1809$ for the powers of $2$ (the sum of
$2/(15 L_k)$), and less than $0.0516$ beyond $e^{10\,000}$ with the linked tail and count. A good expansion
states Lemma 2.2, the cited result of Lee and the computations.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>, Proposition 3.3,
  case (1), and its proof, pp. 1511–1512, with Remark 3.1, p. 1509, and §3.2, pp. 1510–1511.
  Publisher's offprint: <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
