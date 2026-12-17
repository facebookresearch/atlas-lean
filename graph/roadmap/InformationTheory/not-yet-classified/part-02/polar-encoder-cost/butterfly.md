# Counted polar butterfly

For length $2^t$, return the transformed word and the number of
binary XOR gates used. A one-bit input is unchanged. Split a longer word as $(U,V)$, XOR the
halves coordinatewise, and concatenate the recursive outputs on $U\oplus V$ and $V$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §16.4.2, Algorithm 16.4.1, p. 321, for the recursive bit transform; the instrumented XOR count is part of this implementation.
