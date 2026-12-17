# Finite output law of the six-state walk

For $t$ steps starting at the known vertex $v$, choose either neighbor $v+1$ or $v-1$ modulo
six with equal probability at each move. Emit the arrival color and continue from that actual
neighbor. The PMF is on the $t$ emitted bits, not the hidden directions.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.12, p. 131, specifies emitting the current color before moving from the known start. Here the PMF records the next $t$ arrival colors instead, omitting the known initial color; the finite-block indexing differs.
