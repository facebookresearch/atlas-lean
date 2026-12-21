# Finite field size for the nonzero label set

For any positive output length $n$, a field of order $2^m$ has at least $n$ nonzero labels
exactly when $m\ge\lceil\log_2(n+1)\rceil$. At that least integer degree there exists a
binary linear coordinate bijection and an injective assignment of $n$ nonzero labels, as
needed for the even-strength sampler. The natural difference $2^m-1$ counts the nonzero
field elements, with $2^m\ge1$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §5.4, Exercise 5.15, p. 107; the exercise asks for the binary seed length as a function of output length and independence order; here n>0 nonzero field labels require exactly m≥⌈log₂(n+1)⌉, and coordinates and labels exist at that least degree.
