# Tanner code on ordered check ports

For a field $F$, let check $j$ read variable $p_j(i)$ at port $i$ and impose the linear code
$C_j$ on that port word. A global word belongs to this subspace exactly when every ordered
restriction belongs to its prescribed local code. The variables are not checks or edges unless
chosen to be so. A variable may be read by several checks or twice by the same check.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §11.4, Definition 11.4.1, p. 215, and Lemma 11.4.3, p. 216: the source uses one binary code on equal-size views for its design bound; this ordered-port subspace with varying local codes over a field is defined here.
