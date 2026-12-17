# Index width for the short branch

With dictionary size $V$ at block length $n$ and radius $r$, use the natural ceiling logarithm
$\lceil\log_2 V\rceil$. A singleton dictionary uses no index bits.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.10, p. 130, asks for an encoder but specifies no index width. Ceiling-logarithmic indexing, including width zero for a singleton, is chosen here.
