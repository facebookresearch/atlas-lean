# The ordered incidence construction specializes to the binary graph parity code

Given a simple graph with decidable adjacency and finite variable and check subsets $L,R$,
take the ports at each $j\in R$ to be the adjacent variables in $L$, reading each once. Give
each such check the binary even-parity local code, including the empty view if it has no
neighbors. The resulting code on $L$ is the graph incidence parity-check code.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §11.4, Remark 11.4.2(3) and Lemma 11.4.3, p. 216: the source notes the binary parity specialization and gives the regular design bound. The identification here with the incidence matrix allows nonuniform right degrees.
