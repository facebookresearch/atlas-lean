# Positive-dimensional kernel after uniform samples

Let $N>0$. Take an $F$-linear space $V$ of length-$N$ words with symbols in a finite-dimensional
$F$-module $A$. Distinct words of $V$ differ at $d$ or more positions, with $0\le d\le N$. Given
$0\le s\le t$ and $\dim V\le s$, draw $t$ independent uniform positions with replacement. The
probability that a nonzero direction survives is at most $\binom{t}{k}(1-d/N)^k$, where
$k=\max\{t-s,0\}+1$. Natural subtraction clips at zero but is exact because $s\le t$. The estimate
does not use the field size, and a symbol may itself be a vector.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §17.5, Exercise 17.4(1), p. 367, asks for binom(r,r−s+1)(1−δ)^(r−s+1). Here δ=d/N and r=t≥s; the same bound is proved for a surviving nonzero kernel in a general linear word space with finite-dimensional symbols, independently of field size.
