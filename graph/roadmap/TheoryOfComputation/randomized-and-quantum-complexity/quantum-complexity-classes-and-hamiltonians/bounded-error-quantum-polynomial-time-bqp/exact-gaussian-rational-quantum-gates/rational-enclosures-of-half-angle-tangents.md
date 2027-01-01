# Rational enclosures of tan(π/2^j) by the half-angle recursion

For $j \ge 2$ let $t_j = \tan(\pi / 2^j)$, so that $t_2 = 1$ and $0 < t_j \le 1$.

1. **Certificate.** Let $k \ge 2$ and let $a_2, \dots, a_k$ and $b_2, \dots, b_k$ be rational numbers with $a_2 = b_2 = 1$, with $0 \le a_j < 1$ and $0 \le b_j < 1$ for $j > 2$, and with

    $$
    2 a_{j+1} \le a_j (1 - a_{j+1}^2), \qquad 2 b_{j+1} \ge b_j (1 - b_{j+1}^2) \qquad (2 \le j < k) .
    $$

    Then $a_j \le t_j \le b_j$ for all $2 \le j \le k$.
2. **Construction.** Let $N \ge 1$, put $a_2 = b_2 = 1$, and for $2 \le j < k$ let $a_{j+1}$ be the largest and $b_{j+1}$ the smallest multiple of $2^{-N}$ in $[0, 1)$ that satisfies the condition in item 1. These numbers exist, and $b_j - a_j \le 5 \cdot 2^{-N}$ for all $j$. They are computed from $k$ and $N$, both given in unary, in polynomial time.

So the numbers $a_j$, $b_j$ are a certificate for the approximation $a_k$ of $\tan(\pi / 2^k)$ that is checked by rational arithmetic alone.

## Depends on

- [Polynomial-time computable functions](../../../../complexity-classes/the-classes-p-np-and-conp/is-poly-time.md)

## Proof depends on

- [Mean value theorem for real functions](../../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md), for the bound of the half-angle map

## Expansion

A good expansion proves item 1 from the formula for the tangent of a double angle, and item 2 from a bound for the derivative of the half-angle map $y \mapsto \tan(\frac12 \arctan y)$ on $[0, 1]$, with a binary search for each number.

## Related topics

- [Certified rational approximation of cos/sin(2 pi / 2^k) and 1/sqrt 2](../certified-rational-approximation-of-cos-sin-and-1-sqrt-2.md)
- [Cosine of $\pi/2^{n+1}$ as a nested radical](../cos-pi-over-two-pow.md)

## Sources

- ATLAS, [Polynomial-time computable functions](../../../../complexity-classes/the-classes-p-np-and-conp/is-poly-time.md), for the notion of polynomial time only. The main result is derived here.
