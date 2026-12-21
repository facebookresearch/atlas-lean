# Observe a selected set of systematic and parity symbols

Over a field $F$, take a $k$-by-$r$ matrix $A$ and the systematic generator $[I_k\mid A]$.
For a subset $S$ of the $k+r$ positions, this linear map sends a message to just the coordinates
of its encoding indexed by $S$. A left index names a data symbol, a right index a parity symbol.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §5.3, Definition 5.3.2 and Proposition 5.3.3, pp. 101–102; §19.3, eq. (19.2), p. 381: the book projects codewords and separates data from parity. Here restriction of the [I|A] encoding is defined as a linear map for any retained set.
