# Toeplitz generator from its diagonal seed

For any entry type $F$, given natural row and
column counts $k,n$, index the seed by $\max(0,k+n-1)$ positions. With zero-based indexing,
entry $(i,j)$ reads position $k-1-i+j$; thus all entries on a diagonal read the same symbol.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §4.5, Exercise 4.6(2), pp. 88–89; a Toeplitz matrix is constant on diagonals, with one independent uniform draw per diagonal; here a zero-based k×n array reads seed position k−1−i+j; the indexing construction needs no field operations.
