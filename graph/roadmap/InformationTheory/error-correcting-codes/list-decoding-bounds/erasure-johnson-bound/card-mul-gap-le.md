# Integer erasure list bound

Let $C$ be a finite code of length $n$ over a finite
alphabet of size $q$ with decidable equality. Suppose different words differ in at least $d$
positions. Fix $s$ erased positions and any symbol assignment on the rest. Write
$a=\max\{q-1,0\}$. If $as\lt qd$, the number $M$ of compatible codewords satisfies
$M\max\{qd-as,0\}\le qd$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §7.6, Exercise 7.17, p. 157, asks for the relative erasure-list bound and suggests the Plotkin bound (Theorem 4.4.1(2)). Here applying it to compatible words on the erased positions yields the integer inequality with gap $qd-(q-1)s$.
