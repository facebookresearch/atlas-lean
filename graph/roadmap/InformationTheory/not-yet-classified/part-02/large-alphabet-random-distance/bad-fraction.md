# Agreement-tail bound for a random linear encoder

Sample a uniform $n$-by-$k$ matrix
over a finite field with $q$ elements and decidable equality. For any natural threshold $s$,
the fraction of matrices for which a nonzero message gives at least $s$ zeros is at most
$\binom ns q^k/q^s$. No full-rank conditioning is used; zero output for a nonzero input counts
as failure whenever $s\le n$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §11.7, Exercise 11.16, p. 232. The exercise gives the asymptotic target, not a matrix probability formula. Here a uniform, not rank-conditioned, matrix fails the agreement test on at most a binom(n,s)q^(k−s) fraction of draws.
