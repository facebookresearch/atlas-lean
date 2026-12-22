# Finite set of compatible messages

Given a finite field, query set $J$, degree cutoff
$k$ and any partial table $v$, enumerate coefficient vectors of length $k$ and retain precisely
the resulting polynomials matching all present entries on $J$. The table is not read outside
$J$, and absent entries impose no constraint.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §21.2.2, Lemma 21.2.1 and Algorithm 21.2.1, p. 409. The book states efficient $(t-k)$-complete recovery for equal-size sets; this finite enumeration also represents ambiguity and is not the efficient algorithm of the book.
