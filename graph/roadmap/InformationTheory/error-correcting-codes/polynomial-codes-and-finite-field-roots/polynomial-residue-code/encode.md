# Polynomial residue encoder

A message $u\in F^k$ specifies the coefficients of a
polynomial $f$ of degree below $k$. Coordinate $i$ records the first $m$ coefficients of its
Euclidean remainder modulo $E_i$. These determine the remainder when $\deg E_i=m$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §5.4, Exercise 5.21(1), pp. 109–110. The book defines symbols by taking polynomial remainders and labeling the possible remainders over a finite field. Here each symbol is represented by its m coefficients, without needing a field structure on the block alphabet.
