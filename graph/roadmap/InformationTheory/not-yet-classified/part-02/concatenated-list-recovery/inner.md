# Inner list at a received block

Fix a finite input alphabet $A$ and an inner map from
$A$ to length-$m$ words over an alphabet with decidable equality. Given $N$ received blocks,
a coordinate $i\lt N$ and a natural radius $e$, collect every input whose encoded word differs
from block $i$ at no more than $e$ positions.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §14.4, Exercise 14.3(1), p. 299 (inner decoding step).
