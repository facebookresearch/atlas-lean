# Greedy parity-check matrix

Fix a finite field with decidable equality, a natural radius $r$, a height $h$, a length $n$,
and an ordered list of candidate columns of height $h$. Starting from zero columns, append the
first entry not obtainable as a syndrome of a word of weight at most $r$ for the current
matrix. If every entry is forbidden, append zero.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §4.5, Exercise 4.7, p. 89, asks for a $q^{O(n)}$-time construction but specifies no search order. The first-allowed candidate search and its fallback are defined here.
