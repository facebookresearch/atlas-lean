# Exact support and coefficient recovery

Over a field with decidable equality let $f$
have degree less than $n$ and exactly $t$ nonzero coefficients. Let $α≠0$ have distinct
powers $α^e$ for $0≤e\lt n$. Given just the $2t$ measurements $s_i=f(α^{i+1})$, the Hankel
matrix is nonsingular, the scan returns precisely the support of $f$, and reconstruction
returns $f$ itself, including all its coefficients.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §12.4, Exercise 12.2(2)(e), pp. 262–263 asks for finite-field term recovery via a rational congruence. Here the Hankel method reconstructs from $2t$ shifted geometric samples when the support has exactly $t$ elements; it does not establish the requested runtime.
