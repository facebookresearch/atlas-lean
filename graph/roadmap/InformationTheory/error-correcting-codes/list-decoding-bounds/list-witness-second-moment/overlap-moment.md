# Sum over witness overlaps

For a finite alphabet with $q$ symbols and decidable equality, consider $M$ labeled words of
length $n$, radius $e$ and subset size $s$. Sum over ordered centers $y,z$ and $0\le j\le s$.
With $a=\max\{s-j,0\}$, $h=\max\{M-s,0\}$, the summand is $\binom Ms\binom sj\binom
ha\mu^{2a}b_{yz}^j$. Here $\mu$ is the closed-ball volume divided by $q^n$, and $b_{yz}$ is
the size of the intersection of the two closed balls divided by $q^n$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §7.6, Exercise 7.20(3), p. 158 proposes a variance bound and hints at counting overlaps. This weighted sum with exact subset multiplicities and two-ball intersection volumes is defined here.
