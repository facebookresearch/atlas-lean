# Burst correction by Reed–Solomon decoding

Over a field $F$ with distinct evaluation points
$\alpha_1,\dots,\alpha_n$, let $p$ have degree below $k\le n$. Encode its evaluations using
distinct $m$-bit labels, where $m>0$. Suppose the received string differs from that encoding
only within $s$ windows of length $t$. Set $B=s(1+\lceil\max\{t-1,0\}/m\rceil)$. If $2B\lt n-k+1$,
reading the symbol blocks and applying the Berlekamp–Welch decoder with any valid key-equation
solver of budget $B$ returns $p$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §5.4, Exercise 5.16(2), p. 107 (finite precursor; no asymptotic rate claim).
