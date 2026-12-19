# Counting the $\mathcal A_6$ numbers up to $t$

Use the notation of [the Nguyen–Pomerance subfamilies](../nguyen-pomerance-subfamilies.md) and $\nu$ as
in [the bounds on the partner](a6-partner-prime-power-bound.md). For $t > e^{750}$ let $N(t)$ be the
number of $n \in \mathcal A_6$, in the ranges of $\nu$, with $n \le t$. Then

$$
N(t) \le t^{0.84} + \sum_{m < t^{1/4}/L(t)} \;\sum_{\sqrt{t/L(t)} < D < 10\nu t^{3/4}/\sqrt{L(t)}}
\Bigl(1 + \frac{\nu t\, \sigma(m)}{D^2}\Bigr),
$$

where

$$
\sum_{m < t^{1/4}/L(t)} \;\sum_{D < 10\nu t^{3/4}/\sqrt{L(t)}} 1 < \frac{5 \nu t}{L(t)^{3/2}} + 1
\quad\text{and}\quad
\nu t \sum_{m < t^{1/4}/L(t)} \;\sum_{D > \sqrt{t/L(t)}} \frac{\sigma(m)}{D^2}
< \frac{\nu t}{L(t)^{3/2}} + \frac{\nu t^{1/2}}{L(t)}.
$$

## Depends on

- [The Nguyen–Pomerance subfamilies of the amicable numbers](../nguyen-pomerance-subfamilies.md)
- [Bounds on the partner of an $\mathcal A_6$ number](a6-partner-prime-power-bound.md)

## Proof depends on

- [A large divisor of the partner prime to its divisor sum](a6-coprime-divisor-of-the-partner.md), for the divisor $D$ of $n'$ with $\gcd(D, \sigma(D)) = 1$

## Expansion

This node is still to be broken down. The count writes $n' = DM$ and uses the congruence
$\sigma(m) D M \equiv m \sigma(m) \pmod{\sigma(D)}$, which Nguyen and Pomerance cite from C. Pomerance,
*On amicable numbers*, Analytic Number Theory, Springer, Cham, 2015, 321–327 (their reference [17]):
a cited input, to be stated on its own page. Given $m$ and $D$ it bounds the number of solutions
$M < \nu t/D$ by $1 + (\nu t/D)/(\sigma(D)/\gcd(\sigma(m) D, \sigma(D)))$, which is at most
$1 + \nu t\sigma(m)/D^2$ as $\gcd(D, \sigma(D)) = 1$. The two sum bounds use the inequalities
$\sum_{m < B} \sigma(m) < B^2$ and $\sum_{D > B} D^{-2} < 1/B + 1/B^2$, which the source states
without proof. A good expansion states the cited congruence, the count of solutions and these two
inequalities as separate steps.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>, proof of
  Proposition 4.3, p. 1521, second paragraph and the displays after it. Publisher's offprint:
  <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
