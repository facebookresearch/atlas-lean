# Exact finite search on the exceptional parameters

Over a field $F$, given the folded multipliers, a right-hand polynomial $b$, and a cutoff $k$,
enumerate assignments only to zero-pivot indices. Reconstruct the other coefficients by forward
substitution, then keep just the vectors for which every coefficient equation holds, including
exceptional and high rows.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §17.3.2, Corollary 17.3.6 and §17.3.3, Algorithm 17.3.2, p. 361. The book filters a containing affine space; here the test uses a finite coefficient horizon.
