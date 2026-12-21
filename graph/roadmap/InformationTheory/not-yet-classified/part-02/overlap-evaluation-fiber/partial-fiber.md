# All partial data below or at threshold are attainable

In a finite field of order
$q$, take any partial table and query set $J$, and let $u$ be the number of present entries
on $J$. If $u≤k$, exactly $q^{k-u}$ polynomials of degree below $k$ match those entries;
the table need not have been produced by a polynomial. Here $k-u$ does not truncate.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §21.2.2, Algorithm 21.2.1 and Lemma 21.2.1, p. 409. The book states efficient $(t-k)$-complete recovery on equal-size sets; this count for arbitrary partial labels below the threshold is proved here by interpolation and rank-nullity.
