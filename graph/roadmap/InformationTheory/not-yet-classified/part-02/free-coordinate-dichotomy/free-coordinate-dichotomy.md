# Free-coordinate dichotomy and bounded linear repair

Let $C\subseteq F^\iota$ be a linear code of dimension $k$ over a field on a finite coordinate
set with decidable equality. Fix $i$ and let $e_i$ be its unit vector. Membership $e_i\in C$
is equivalent to vanishing at $i$ of every word of the dual (the dot-product orthogonal code).
In that case any codeword may take any replacement value at $i$ while its other entries remain
fixed. The punctured code has dimension $\max\{k-1,0\}$, and no function of the remaining
entries can determine the deleted value on all codewords. Otherwise puncturing is injective,
preserves dimension, and the deleted symbol is a fixed linear combination of at most $k$
distinct other coordinates. An empty combination is permitted for a coordinate identically zero.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §19.6, Exercises 19.1 and 19.3, pp. 387–388. The book asks for a dual-check-or-free alternative and a locality bound. Here the punctured dimensions and exact repair obstruction are proved over any field; the fixed linear repair applies only to nonfree coordinates.
