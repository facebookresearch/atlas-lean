# Simultaneous failure bound

Fix a $q$-element field with decidable equality, natural $0\le k\le n$ with $n>0$, and
positive distances $d,e$. Write $x^- = \max\{x-1,0\}$, $h=\max\{n-k,0\}$ and
$V_j=\sum_{i\lt j}\binom ni(q^-)^i$. Put $B=(V_d)^-(q^k)^-+(V_e)^-(q^h)^-$. For a uniform
$k$-dimensional linear code, the probability that its distance is below $d$ or its orthogonal
dual has distance below $e$ is at most $B/(q^n)^-$. The zero code has infinite minimum
distance.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §4.5, Exercise 4.4, p. 88, asks for the two GV bounds. Here counting nonzero incidences in the two low-weight balls gives the explicit finite upper bound on the union of failures for one code and its actual dual.
