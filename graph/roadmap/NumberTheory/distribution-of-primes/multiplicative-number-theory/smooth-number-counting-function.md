# Smooth-number counting function $\Psi(x, y)$

For real $x \ge 1$ and $y \ge 1$, the smooth-number (or friable-number) counting function $\Psi(x, y)$ counts the positive integers $n \le x$ whose largest prime factor is at most $y$.

For every positive integer $n \ge 1$, let $P^+(n)$ denote its largest prime factor, with the convention $P^+(1) := 1$. For real numbers $x \ge 1$ and $y \ge 1$, define the $y$-smooth (or $y$-friable) counting function by

$$
\Psi(x, y) := \#\bigl\{n \in \mathbb{Z} : 1 \le n \le x,\; P^+(n) \le y\bigr\},
$$

that is, the number of integers in $[1, x]$ that are [smooth over](../../arithmetic-functions/special-integer-classes/smooth-numbers/is-smooth-over.md) the set of primes $P = \{p \text{ prime} : p \le y\}$. When $y > 1$, the logarithmic smoothness ratio is defined by

$$
u := \frac{\log x}{\log y} \ge 0.
$$

For $1 \le x \le y$ (i.e. $0 \le u \le 1$) every integer $n \le x$ satisfies $P^+(n) \le n \le y$, so $\Psi(x, y) = \lfloor x \rfloor$; for $y < 2$, $\Psi(x, y) = 1$.

## Depends on

- [Integers divisible only by primes from a given set](../../arithmetic-functions/special-integer-classes/smooth-numbers/is-smooth-over.md)

## Proof depends on

None.

## Sources

- A. Hildebrand and G. Tenenbaum, *Integers without large prime factors*, [J. Théor. Nombres Bordeaux 5 (1993), no. 2, 411–484](https://doi.org/10.5802/jtnb.101), Section 1.
- G. Tenenbaum, [*Introduction to Analytic and Probabilistic Number Theory*](https://doi.org/10.1090/gsm/163), 3rd ed., AMS Graduate Studies in Mathematics 163 (2015), Chapter III.5, Section 5.1, p. 512.
