# Each syndrome class corrects one symbol error

For a finite set of positions $I$,
embed a decidable alphabet $A$ in a field $F$. Let the check columns $v_i$ be nonzero in an
$F$-vector space, with every two different columns linearly independent. If distinct words
$x,y$ have equal check sums $\sum_i e(x_i)v_i=\sum_i e(y_i)v_i$, then they differ in at least
three coordinates. This applies also to a nonzero syndrome.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §2.7, Exercise 2.23, p. 49; The exercise asks for a six-letter distance-three construction. Here any injectively field-labeled alphabet and nonzero, pairwise independent check columns give pairwise distance at least three within every syndrome class, including a nonzero class.
