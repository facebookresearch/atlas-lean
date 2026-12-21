# Exact spectral mass after deleting one constant mode

Let $G$ be a finite simple undirected $d$-regular graph on $n\ge2$ vertices, with decidable
vertex equality and adjacency. The all-ones vector is an eigenvector of its real adjacency
matrix with eigenvalue $d$. In the eigenvalue list $\mu_j$ of an orthonormal eigenbasis,
delete any one occurrence of $d$. The remaining squared eigenvalues sum to $d(n-d)$. If $d$
is repeated, the other copies remain in the sum. Thus any nonnegative two-sided bound $L$
on the remaining magnitudes satisfies $(n-1)L^2\ge d(n-d)$. In particular, for any real
$c\ge0$ with $n-d\ge c(n-1)$ one has $L\ge\sqrt{cd}$. Subtractions here are real.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §11.7, Exercise 11.11(1)–(3), pp. 229–230. The requested square-root bound is proved here for any common upper bound on all nonconstant magnitudes, not their printed extremal minimum. Deleting one occurrence of $d$ leaves squared mass exactly $d(n-d)$.
