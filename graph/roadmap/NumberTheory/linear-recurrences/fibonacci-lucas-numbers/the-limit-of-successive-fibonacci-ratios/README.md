# The limit of successive Fibonacci ratios

Let $F_0=0$, $F_1=1$ and $F_{n+2}=F_n+F_{n+1}$. In the real numbers, $F_{n+1}/F_n$ tends to $(1+\sqrt5)/2$ as the natural index $n$ tends to infinity. The quotient at $n=0$ is assigned $0$.

## Idea

Binet’s formula has two exponential terms. One base is greater than one and the other has absolute value less than one, so their relative sizes separate as the index increases.

## Statements

- [Convergence to the positive golden root](convergence-to-the-positive-golden-root.md) — `tendsto_fib_succ_div_fib_atTop`.
- [Binet’s formula for natural indices](binet-s-formula-for-natural-indices.md) — provides the closed form used to compare successive terms.
