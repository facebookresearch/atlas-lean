# Recovery and the adaptive query bound

For any population of size $N$, any $d>0$, and any hidden set $S$, the Boolean OR oracle gives
exact recovery. With $h=\lceil\log_2\lceil N/d\rceil\rceil$ (zero if $N=0$), the realized
number of queries is at most $d+2h|S|$. In particular, when $1\le d\le N$ and $|S|\le d$,
this is at most $d(1+2h)$, including $d=N$ where $h=0$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §22.6, Theorem 22.6.1, p. 428, and §22.7, Exercise 22.1, p. 429, state the asymptotic test count and ask for its upper bound. Exact recovery and the realized bound $d+2h|S|$ for the specified padded algorithm are proved here.
