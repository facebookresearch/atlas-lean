# Binary Reed–Muller majority-logic decoder

Given a table $w$ on the binary $m$-cube
(points indexed by their sets of nonzero coordinates) and order $r$, initialize all squarefree
monomial coefficients to zero. For $t=r,r-1,\ldots,0$, subtract the evaluation of the previously
computed coefficients from $w$. For each coordinate set $S$ of size $t$, take the parity of
this residual on each face obtained by fixing the coordinates outside $S$. Assign the coefficient
of $S$ the majority of these parities, using zero for a tie. Return the table of coefficients.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), draft dated August 26, 2025, §13.2.1, Algorithm 13.2.1, p. 280, for $r<m$; the definition for all $r$ is this file's.
