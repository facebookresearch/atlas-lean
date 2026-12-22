# Reconstruction from the measured samples

For a field with decidable equality, let
$n$ be the exponent bound, $α$ the ratio, and $s_i$ the samples at $α^{i+1}$ for $i<2t$.
Enumerate the scanned exponents in increasing order. Solve the transposed Vandermonde
system for the first $t$ samples and divide each answer by its node to undo the initial shift.
If the scan has the wrong size return zero; no correctness guarantee is given on invalid data.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §12.4, Exercise 12.2(2)(e), pp. 262–263 (recovery of terms; no running-time assertion).
