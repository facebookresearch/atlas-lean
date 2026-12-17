# Exact fiber size for an attained observation

Over a finite field of size $q$, store
a degree-below-$k$ polynomial $f$ on $S$ and query $J$. Exactly $q^{\max(0,k-|S∩J|)}$
polynomials of degree below $k$ are compatible with the returned entries. This equals one
above or at the threshold, and covers empty overlap as well as $k=0$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §21.2.2, Lemma 21.2.1, p. 409, states $(t-k)$-completeness and efficient implementation for equal-size sets. The exact finite fiber count is derived here.
