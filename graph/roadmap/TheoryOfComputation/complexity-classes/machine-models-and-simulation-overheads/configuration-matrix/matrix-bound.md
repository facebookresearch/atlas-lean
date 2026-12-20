# Polynomial matrix length and logarithmic address width

Suppose the work window has at most $a\lfloor\log_2(n+2)\rfloor+b$ bits. Put
$K=q2^{2b}+1$. The matrix has at most $K^2(n+2)^{4a+2}$ entries. Every in-range address, vertex
identifier and work word therefore fits in a constant times $\lceil\log_2(n+2)\rceil$ bits for
fixed $q,a,b$. The bound is on the indexed integer representation, not bit-operation time.

## Sources

- quantitative configuration count for Arora–Barak, joint 8 January 2007 web draft, §4.4, proof of Theorem 4.16, pp. 85–86, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives a polynomial matrix and logarithmic workspace; the mixed-radix factors are ours.
