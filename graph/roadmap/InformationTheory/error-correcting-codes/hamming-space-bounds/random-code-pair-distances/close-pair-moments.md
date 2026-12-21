# Mean and variance of the close-pair count

Choose each of the $M$ labeled codewords
independently and uniformly over all length-$n$ words on a nonempty $q$-letter alphabet.
For natural $e$, let $P$ be the radius-$e$ ball volume divided by $q^n$, and put
$\mu=\binom M2 P$. The number of pairs with distinct labels at distance at most $e$ has mean
$\mu$ and variance $\mu(1-P)$.
No linearity or injectivity is assumed. Distinct edge indicators are pairwise independent,
including pairs sharing one message; this does not assert joint independence of all edges.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §4.5, Exercise 4.5(1)–(2), p. 88. The exercise asks for typical distance and suggests Chebyshev. The exact mean μ and variance μ(1−P), including pairs that share a message label, are proved here.
