# Nonzero interpolating relation for all received blocks

Let $F$ be a field, $N$ the
number of blocks, $m$ their width, and $1≤s≤m$. Put $k=m-s+1$ (here $m-s≥0$) and
$D=\lfloor Nk/s\rfloor$. For arbitrary points $x_i∈F$ and received difference coordinates
$w_{i,0},\ldots,w_{i,m-1}$, there exist $s$ polynomials $A_j$ of degree at most $D$, not all
zero. In each block, apply $A_j(T)(x_i)$ to the length-$k$ window starting at $j$. The sum
of the resulting vectors is zero. No independence of the equations or of windows is assumed.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §17.5, Exercise 17.5, first (e), Eq. (17.21), p. 369; the problem evaluates A_j(T) at prime-field block points in its window equations; the requested D=⌊N(m−s+1)/s⌋ is proved sufficient over any field for arbitrary points and windows, including s=m.
