# Erasure-list achievability with an entropy rate bound

Fix a finite alphabet of size $q\ge2$ with decidable equality. Take natural $L,n,s,k$ with
$n>0$, $s\le n$ and $k\le n$. Set $\rho=\max\{n-s,0\}/n$, and write $h(\rho)$ for the binary
entropy in nats. If $k/n<[L(1-\rho)-h(\rho)/\ln q]/(L+1)$, there is a code of exactly $q^k$
words for which at most $L$ codewords agree with any assignment on any set of at least $s$
coordinates.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §7.6, Exercise 7.14(2), p. 155, asks for rate $L(1-\rho)/(L+1)-H_q(\rho)/L-\gamma$. Here a different finite strict criterion uses binary entropy in nats divided by $\ln q$ and by $L+1$, and gives exactly $q^k$ words.
