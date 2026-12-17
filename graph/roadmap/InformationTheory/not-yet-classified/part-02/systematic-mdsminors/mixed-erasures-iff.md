# A mixed erasure pattern is recoverable precisely when its parity minor is invertible

Let $A$ be a $k$-by-$r$ parity block over a field. Erase data positions $I$, retain parity
positions $J$, retain every data position outside $I$, and erase the other parity positions.
Choose any bijection $e:I\simeq J$ (so the numbers erased and retained on the respective sides
agree). Every assignment of the retained symbols determines exactly one original message if and
only if the determinant of $(A_{i,e(j)})_{i,j\in I}$ is nonzero. The empty minor is allowed.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §5.3, Proposition 5.3.3, pp. 101–102, gives the information-set property of MDS codes. The iff for one mixed pattern is proved here: with missing data I and retained parity J of equal size, the projection is bijective exactly when the corresponding reindexed minor is nonsingular, including the empty minor.
