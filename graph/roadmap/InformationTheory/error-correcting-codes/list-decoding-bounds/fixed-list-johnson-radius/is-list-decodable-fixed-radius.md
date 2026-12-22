# Finite-list Johnson radius

Let $C$ be a finite code of positive length $n$ over an
alphabet of $q\ge2$ letters with decidable equality. Distinct codewords differ in at least $d$
positions. Fix a natural list budget $L$ and a nonnegative integer radius $e$. Put
$J_q(x)=(1-1/q)(1-\sqrt{\max\{0,1-qx/(q-1)\}})$. If $e/n\lt J_q(Ld/((L+1)n))$, every
radius-$e$ Hamming ball contains at most $L$ members of $C$. Hamming distance counts the
coordinates where two words differ.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §7.3, Theorem 7.3.1 and §7.6, Exercises 7.6–7.8, pp. 140–143, 152–153. Excluding lists of size $L+1$ gives the sharpened factor $L/(L+1)$ here.
