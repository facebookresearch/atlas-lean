# Recovery at the overlap threshold

For finite sets $S,J$ over a field and a polynomial
of degree below $k$, the erasure decoder returns that polynomial exactly when $|S∩J|≥k$, and
returns none below that threshold. For $|S|=|J|=t$ and $k≤t$ this is equivalent to at most
$t-k$ missing points of $S$; this subtraction is nonnegative.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §21.2.2, Lemma 21.2.1 and Algorithm 21.2.1, p. 409. The lemma states $(t-k)$-completeness and polynomial-time implementability; here arbitrary set sizes are allowed and the returned option is specified exactly, without a cost claim.
