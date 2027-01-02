# Encoding pairs of words by radix expansions in coprime bases

For integers $s \ge 1$ and $b \ge s + 2$ and a word $u = u_1 \cdots u_m$ over the digits $\{1, \dots, s\}$ let

$$
r_b(u) = \sum_{i=1}^m u_i\, b^{-i} ,
$$

so that the empty word gives $0$. Then $0 \le r_b(u) \le 1 - b^{-m}$,
$r_b(uv) = r_b(u) + b^{-|u|} r_b(v)$, and $r_b$ is injective on words over $\{1, \dots, s\}$.

Let $c \ge t + 2$ be another base, with $t \ge 1$ and $\gcd(b, c) = 1$. Then the map

$$
(u, v) \longmapsto r_b(u) + r_c(v)
$$

is injective on pairs of a word $u$ over $\{1, \dots, s\}$ and a word $v$ over $\{1, \dots, t\}$.

## Expansion

A good expansion states the injectivity of $r_b$ on a page of its own.

## Depends on

None.

## Sources

- The result is derived here.
