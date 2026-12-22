# Interpolate the visible query entries

For a query set $J$, degree cutoff $k$ and
partial table $v$, discard absent entries, interpolate on all remaining nodes and return the
polynomial only if there are at least $k$ nodes and its degree is below $k$. Thus inconsistent
extra observations are not silently ignored.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §21.2.2, Algorithm 21.2.1 and Lemma 21.2.1, p. 409. The book states $(t-k)$-completeness and efficient implementation for equal-size sets; here Lagrange interpolation gives an algebraic decoder with no runtime estimate.
