# Sparsity-budget query bound

For $d>0$ and any hidden set of size at most $d$ among $N$ individuals, the trace length is at
most $d(1+2h)$ with $h$ the least natural number satisfying $N\le d2^h$. For $N\ge d$, this
height is $\lceil\log_2(N/d)\rceil$, so the bound is $O(d(1+\log(N/d)))$. The additive $d$
counts the initial block tests even when $N=d$ or the hidden set is empty.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §22.6, Theorem 22.6.1, p. 428, and §22.7, Exercise 22.1, p. 429, state the asymptotic count and ask for the adaptive upper bound. Here $d(1+2h)$ includes the initial $d$ tests, including when $d=N$; no lower bound is proved.
