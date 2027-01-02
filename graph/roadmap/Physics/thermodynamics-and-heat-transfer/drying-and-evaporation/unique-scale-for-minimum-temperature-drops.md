# Uniqueness of the scale for temperature drops subject to minima

Let $n \ge 2$ be an integer, and for $1 \le i \le n$ let $m_i, b_i > 0$ be real
numbers. Suppose $D > \sum_{i=1}^n m_i$. If real numbers $c_1, c_2 > 0$ both satisfy

$$
\sum_{i=1}^n \max\{m_i, c_1 b_i\} = D
= \sum_{i=1}^n \max\{m_i, c_2 b_i\},
$$

then $c_1 = c_2$.

At any solution $c$, the inequality $D > \sum_{i=1}^n m_i$ forces at least one
index $j$ to satisfy $c b_j > m_j$. For any larger scale $c' > c$, every summand is
nondecreasing and the $j$-th summand strictly increases since $b_j > 0$, even though
$S(c) = \sum_{i=1}^n \max\{m_i, c b_i\}$ may be constant on
$[0, \min_i (m_i / b_i)]$.

## Depends on

None.

## Proof depends on

- Termwise comparison of finite sums with one strict inequality (plain text).

## Sources

- Derived here for the temperature allocation problem.
