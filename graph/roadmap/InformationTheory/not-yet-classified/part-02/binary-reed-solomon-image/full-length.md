# Full-length binary Reed–Solomon parameters

Let $t≥1$, $Q=2^t$, and let $α$ enumerate
all elements of a field $K$ of size $Q$ over $\mathbb F_2$. Choose any
binary basis of length $t$ and any $0≤k≤Q$. Expanding the full Reed–Solomon code of polynomials
of degree below $k$ gives a binary code of length $tQ$, dimension $tk$ and rate $R=k/Q$.
Its minimum distance is at least $Q-k+1$, and every distinct pair has relative bit distance at
least $(1-R)/\log_2(tQ)$. The subtraction is nonnegative since $k≤Q$; the zero code has
infinite minimum distance, not finite distance $Q+1$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §10.5, Exercise 10.1, p. 195; §2.7, Exercise 2.18(2), pp. 47–48; the exercises ask for parameters of binary expansions and the binary RS relative-distance bound. Here full length Q=2^t and integral symbol dimension k give length tQ, binary dimension tk, rate k/Q and bit distance at least Q−k+1 for any basis.
