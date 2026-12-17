# The polynomial-quotient check is independent of the solver

Fix distinct nodes in a
field, an arbitrary word of $n$ received symbols, and $2e+k\le n$. Suppose both pairs
$(Q_j,E_j)$ satisfy the same Welch–Berlekamp equations: each $E_j$ is monic of degree $e$,
each numerator has degree below $e+k$, and its value at each node is the received symbol
times the corresponding denominator value. For every polynomial $P$, the first pair has
$Q_1=PE_1$ exactly when the second has $Q_2=PE_2$. In particular, either both division
checks succeed with the same polynomial quotient, or neither succeeds.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §12.1, Claim 12.1.5 and Algorithm 12.1.1, pp. 241–242, for uniqueness of the ratio used by the polynomial division check.
