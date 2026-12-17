# Distance of the column-by-column generator

Take a finite field of size $q$ with
 decidable equality, a positive target distance $d$, a message length $k$, and a block length
 $n$. Let $V$ count the length-$n$ field words of Hamming weight below $d$. If
 $(\max\{q^k-1,0\})V\lt q^n$, construct $G$ by minimizing the conditional bad-word count at each step,
 starting with all message weights zero. The map $m\mapsto mG$ is injective, and every nonzero
 message encodes to a word of weight at least $d$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §4.5, Exercise 4.8(1)–(4) and Algorithm 4.5.1, pp. 89–90 (finite correctness criterion; no implementation complexity is asserted).
