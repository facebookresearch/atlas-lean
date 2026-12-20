# Laplace's binary code assignment and redundancy

For a length-$n$ binary word with $w$
ones, assign probability $Q_n(w)=1/((n+1)\binom nw)$. The ratios for appending a one or zero
are $(w+1)/(n+2)$ and $(n-w+1)/(n+2)$, respectively, for $0\le w\le n$. Under independent
Bernoulli draws with success probability $t\in[0,1]$, let $B$ be the binomial law of the
number of ones. The expected excess ideal code length in nats, relative to the true word law,
is $\log(n+1)-H(B)$ and therefore at most $\log(n+1)$. Equality is attained by a deterministic
source. In particular the worst-case redundancy is exactly $\log(n+1)$ at every blocklength.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §13.5, Remark 13.5 and (13.30)–(13.31), p. 254, gives the binary Laplace assignment, the add-one rule, the ideal-length redundancy and its endpoint values in bits. This formalization rewrites the redundancy using binomial entropy in nats and proves the exact maximum at every blocklength. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
