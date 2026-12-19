# Parameters of the constructed kernel code

For a finite field of size $q$ with decidable equality, suppose the supplied list includes
every height-$h$ candidate. Let $n>0$, $d\ge2$, $m=\max\{n-1,0\}$, $r=\max\{d-2,0\}$ and
$u=\max\{q-1,0\}$. If $\sum_{i=0}^r\binom mi u^i\lt q^h$, the greedy check matrix has a kernel of
dimension at least $\max\{n-h,0\}$. All its nonzero words have at least $d$ nonzero
coordinates, so its minimum distance is at least $d$, with infinite distance for the zero
code.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §4.5, Exercise 4.7, p. 89, asks for construction on the GV bound in $q^{O(n)}$ time. Here the strict ball-volume criterion proves the kernel dimension and distance bounds, not running time.
