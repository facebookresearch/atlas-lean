# Every rate below erasure capacity is achievable by linear codes

Over a finite field
of order $q$, fix an erasure probability $p\in[0,1]$ and a target rate $0\le R<1-p$. Some
constant $a>0$ and cutoff $N$ work for all lengths $n\ge N$: a single check matrix has kernel
dimension at least $Rn$ over that field, and for every kernel word its unique-completion error
probability is at most $2\exp(-an)$. The revealed erasure mask has independent Bernoulli-$p$
coordinates; there is no averaging over transmitted messages in the conclusion.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.7(3)–(4), p. 130, asks for reliable linear communication at rates below $1-p$. Here a check matrix is shown to exist at every sufficiently large length with dimension at least $Rn$ and error at most $2\exp(-an)$ for each codeword; no converse or complexity estimate is claimed.
