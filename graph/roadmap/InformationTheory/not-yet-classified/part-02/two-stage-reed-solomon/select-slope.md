# Finite slope search

Fix a finite binary extension $F$ with decidable equality, a
binary coordinate map $φ$ of dimension $s$, a weight threshold $d$, and a list of $L$ slopes
given as an enumeration of $F^×$. Test the same proposed slope on all nonzero messages.
Return the first slope that passes, or none if the ensemble contains no such slope.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §10.5, Exercise 10.11, p. 197, asks for selection of a suitable inner code as part of a fully explicit family. Here a finite search on a supplied enumeration tests every nonzero message and returns the first passing slope, or none.
