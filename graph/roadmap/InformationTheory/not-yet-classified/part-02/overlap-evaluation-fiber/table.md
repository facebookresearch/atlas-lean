# Partial evaluation table

For a polynomial $f$ over a field and a finite set $S$,
store $f(a)$ at each $a∈S$; at other inputs the entry is absent. Equal values at distinct
nodes are still different evaluation pairs.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §21.2.2, Algorithm 21.2.1 and Lemma 21.2.1, p. 409. The book states $(t-k)$-completeness with efficient implementation for size-$t$ sets; here the partial lookup allows any finite $S$.
