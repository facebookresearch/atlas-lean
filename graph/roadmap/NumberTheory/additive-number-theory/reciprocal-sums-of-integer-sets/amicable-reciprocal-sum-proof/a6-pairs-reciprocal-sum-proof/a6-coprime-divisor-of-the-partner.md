# A large divisor of the partner prime to its divisor sum

Use the notation of [the Nguyen–Pomerance subfamilies](../nguyen-pomerance-subfamilies.md) and $\nu$ as
in [the bounds on the partner](a6-partner-prime-power-bound.md). Let $t > e^{750}$ and let
$n \in \mathcal A_6$, in the ranges of $\nu$, satisfy $t^{0.84} < n \le t$. Write
$n' = q_1 q_2 \cdots q_l$ with pairwise coprime prime powers $q_1 > q_2 > \cdots > q_l$. Then
$q_1 = p'$ and every $q_i$ is less than $10 \nu t^{1/4}$. Let $i$ be least with
$D = q_1 q_2 \cdots q_i > \sqrt{t/L(t)}$. Then

$$
D < \frac{10\,\nu\, t^{3/4}}{\sqrt{L(t)}},
$$

every prime factor of $D$ is greater than $31 L(n)$, and $\gcd(D, \sigma(D)) = 1$.

## Depends on

- [The Nguyen–Pomerance subfamilies of the amicable numbers](../nguyen-pomerance-subfamilies.md)
- [Bounds on the partner of an $\mathcal A_6$ number](a6-partner-prime-power-bound.md)

## Expansion

This node is still to be broken down. The source states these facts in a few lines: it notes that a
prime factor of $D$ below $31 L(t)$ would force $D < 31 L(t)\sqrt{t/L(t)} < t^{0.51}$, that
$(31 L(t))^{4 \log\log t} < t^{0.32}$, and that $n \notin \mathcal A_1 \cup \mathcal A_2$ then rules
this out, and it deduces the coprimality from $n \notin \mathcal A_4$. A good expansion proves
$q_1 = p'$ and the bound on the $q_i$ (from the bound on $p'$ and $n' \notin \mathcal A_2$), the
deduction that all prime factors of $D$ exceed $31 L(n)$, and the deduction of
$\gcd(D, \sigma(D)) = 1$ from $n \notin \mathcal A_4$, each as its own step.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>, proof of
  Proposition 4.3, p. 1521, first paragraph. Publisher's offprint:
  <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
