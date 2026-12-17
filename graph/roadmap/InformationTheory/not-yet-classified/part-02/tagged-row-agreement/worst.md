# Finite worst-case tagged tail

Among all profiles $0\le s_i\le q$ with $\sum_i s_i\le t$, maximize the actual tail with
success probabilities $s_i/q$. For $D,q>0$ this uses mean at most $t/(Dq)$ on the grid
$1/q$. At full agreement it retains the grid restriction instead of replacing the maximum
by the power of the mean bound.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §8.1, Definition 8.3, p. 288; the supremum is implemented as an attained finite grid maximum, including the endpoint.
