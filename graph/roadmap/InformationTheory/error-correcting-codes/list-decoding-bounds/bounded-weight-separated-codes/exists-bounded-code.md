# Separated codewords in a single bounded-weight ball

Let $A$ be a finite alphabet of size $q\ge2$ with decidable equality and a distinguished zero.
Fix positive length $n$, natural $M$, and real $0\le u\lt \rho\le1$. Set $\theta=2u-qu^2/(q-1)$
and choose $0\lt \eta\lt \theta$. If $M\exp(-2n(\rho-u)^2)+M^2\exp(-2n\eta^2)<1$, there is a code
with exactly $M$ distinct words, all of weight at most $\rho n$, in which different words have
Hamming distance at least $(\theta-\eta)n$. Weight counts nonzero positions.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §7.6, Exercise 7.9(1)–(2), p. 153, asks for bounded-weight codes of asymptotically positive rate near the displayed distance threshold. The finite sufficient inequality with two exponential tails and an exact requested cardinality $M$ is proved here.
