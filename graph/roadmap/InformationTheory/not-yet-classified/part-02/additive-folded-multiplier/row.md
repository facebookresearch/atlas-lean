# Row recurrence for the variable multiplier

Over a field, row zero represents $Xf$.
For the transition from row $i$ to row $i+1$, apply $L$ to each entry in place, then add
a copy of each entry shifted one column right and evaluated at $X+1$. Entries not present
in row zero are zero. Indices $i,j$ start at zero.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §17.5, Exercise 17.5(d), p. 369; the exercise asks for a matrix taking the m−s+1 iterates of f to those of Xf over F_p; here the rows are built recursively by applying L and adding the previous row shifted and evaluated at X+1.
