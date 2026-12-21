# High relative distance with an explicitly bounded alphabet

For positive integers $m,b$,
use a field of $q$ elements with decidable equality where $q\ge2^{4m}$. At length $n=2mb$,
choose a uniform generator on $b$ message symbols. Except on a fraction at most $2^{-n}$,
the generated code has rate $1/(2m)$ and its distinct codewords are separated in more than
$\max\{n-2b,0\}$ positions, giving relative distance greater than $1-1/m$.
The failure fraction counts
matrices for which a nonzero message has at least $2b$ zero entries. Choosing $q=2^{4m}$
is possible for every $m$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §11.7, Exercise 11.16, p. 232. The exercise asks for distance 1−ε at rate Ω(ε) over a 2^{O(1/ε)} alphabet. Here n=2mb and q≥2^(4m) give rate 1/(2m), relative distance greater than 1−1/m and failure at most 2^(−n).
