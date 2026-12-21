# Forward substitution with specified exceptional coordinates

For $k$ coefficients,
field multiplier $γ$, multipliers $A_i$, right-side coefficient vector $b$ and parameter tuple
$u$ indexed by the zero pivots, solve each nonzero pivot after the previous coefficients are
known. At a zero pivot copy the supplied parameter. The map is jointly linear in $(b,u)$,
hence affine in $u$ for fixed $b$. It need not satisfy all equations.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §17.3.2, (17.15)–(17.16), p. 360, and Corollary 17.3.6, p. 361. The book gives a containing affine space; here the triangular map is defined recursively.
