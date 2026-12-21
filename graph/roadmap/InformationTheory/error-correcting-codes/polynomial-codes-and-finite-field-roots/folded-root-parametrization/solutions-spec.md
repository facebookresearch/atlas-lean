# The parametrized search solves the polynomial identity exactly

Over a finite field,
for any multiplier $γ$, coefficient polynomials $A_i$ and right side $b$, the returned
vectors of length $k$ are precisely those satisfying the full folded equation. In particular,
a zero pivot need not extend to a solution even if its own coefficient is absent in that row.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §17.3.2, Claim 17.3.5, pp. 358–360, and §17.3.3, Algorithm 17.3.2, p. 361. The claim describes pivot freedom row by row; here the full consistency test is proved.
