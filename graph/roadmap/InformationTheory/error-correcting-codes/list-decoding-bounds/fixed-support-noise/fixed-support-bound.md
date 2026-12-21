# Fixed-support ambiguity bound

Let $C$ be a finite code of length $n$ over a finite
alphabet of $q$ symbols, with distance at least $d$ between distinct codewords. Fix $c\in C$
and a set $S$ of $r\lt d$ positions. There are $T=\max\{q-1,0\}^r$ words differing from $c$ on
precisely $S$. Let $B$ count those within Hamming distance $r$ of a second codeword. Then
$B\max\{q-1,0\}^{\max\{d-r-1,0\}}\le\binom{n}{r}T$. If $2r\lt d$ then $B=0$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §7.5, Theorem 7.5.1, pp. 147–151. The proof counts agreement masks to bound the large-alphabet exceptional fraction. Here masks of exactly $r$ possible disagreements yield the binomial factor and the finite exponent $d-r-1$; when $2r<d$ no rival exists.
