# Cubic-time correction of Reed–Solomon errors and erasures

A length-$n$, dimension-$k$
Reed–Solomon code over a finite field admits a decoder running in $O(n^3)$ time with unit-cost
field arithmetic. On distinct evaluation points and any received word with $s$ marked erasures,
it recovers the coefficients of every message polynomial of degree less than $k$ having $e$
disagreements outside the erasures whenever $2e+s\lt n-k+1$. This includes pure errors and pure
erasures. The time bound is uniform in the word, points and field: a fixed random-access program
uses labels for field symbols, a separate erasure label, and constant-time field-operation tables.
The tables represent the given field, not a precomputed decoding table.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), draft dated August 26, 2025, §14.2, Theorems 14.2.1–14.2.2, p. 292; the uniform random-access-machine formulation with field-operation tables is this statement's.
