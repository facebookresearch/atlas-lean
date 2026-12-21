# Correction of mixed errors and erasures

At distinct field points, a length-$n$
Reed–Solomon word encodes a polynomial $p$ of degree less than $k$, with $k\le n$. Let $s$
coordinates be erased and let $e$ of the retained evaluations disagree with $p$. If
$2e+s\lt n-k+1$, puncturing the erasures and solving the key equations recovers $p$. This
includes the errors-only and erasures-only cases and does not depend on the values stored at
erased coordinates.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), draft dated August 26, 2025, §14.2, Theorems 14.2.1–14.2.2, p. 292, over finite fields; the statement over arbitrary fields is proved here.
