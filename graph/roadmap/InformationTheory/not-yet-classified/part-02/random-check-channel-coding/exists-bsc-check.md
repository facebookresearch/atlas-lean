# Finite error bound for a binary linear code

Fix length $n>0$, check budget $h$ and independent bit flips with probability $0\le
p\lt r\le1/2$. Put $h_b(r)$ for binary entropy in nats. If $h\ln2\ge n(h_b(r)+g)$ for a real $g$,
some binary check matrix has kernel dimension at least $\max\{n-h,0\}$. Its decoder searches
the ball of radius $\lfloor rn\rfloor$ for a unique error with the received syndrome. For
every transmitted kernel word the failure probability is at most $\exp(-2n(r-p)^2)+\exp(-gn)$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.4, p. 129, asks for linear-code capacity achievability. The ball-radius decoder and its explicit finite sum of two exponential error terms are proved here.
