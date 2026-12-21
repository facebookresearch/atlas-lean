# Zero-error expected rate within arbitrary entropy slack

For a Bernoulli probability $p\le1/2$ and any $\eta>0$, some fixed cutoff fraction $q$ in
$[0,1]$ gives mean bits per input bit at most $H_2(p)+\eta$ for all sufficiently large block
lengths. For a fair source one may take $q=1$; when $p<1/2$ a cutoff between $p$ and $1/2$
suffices. This is an expected-length guarantee, not a worst-case compression bound.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.10(1)–(2), p. 130, asks for exact reconstruction and a mean-length target $H_2(p+\varepsilon)$. Here the distinct target $H_2(p)+\eta$ holds eventually for any positive slack, including at $p=1/2$.
