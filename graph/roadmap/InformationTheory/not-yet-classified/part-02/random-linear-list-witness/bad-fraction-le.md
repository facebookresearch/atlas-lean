# List failure bound from rank witnesses

Let $F$ be a finite field with $q$ elements, fix $k\le n$, and choose a $k$-dimensional
subspace of $F^n$ uniformly. For natural $e,L$, put $t=\lceil\log_q(L+1)\rceil$,
$h=\max\{n-k,0\}$, and let $V$ count words in a closed Hamming ball of radius $e$. The
probability that at least one such ball contains more than $L$ members of the chosen subspace
is at most $q^n V^t/q^{ht}$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §7.6, Exercise 7.10, (7.28), p. 154. The exercise asks about the asymptotic rate condition. Here for t=⌈log_q(L+1)⌉ and ball volume V a union bound over centers and rank witnesses gives finite failure probability at most q^n V^t/q^{(n−k)t}.
