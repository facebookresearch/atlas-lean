# Prefix parsing on every reachable word

Fix $v$, a horizon of $t$ moves, and any output word $w$ of positive mass. Parsing its binary
encoding followed by an arbitrary suffix $s$ recovers $w$ and leaves $s$ intact.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.12, p. 131, suggests compression via a reduced state diagram. Recovery of every supported word while preserving an arbitrary trailing bit string is a finite parser guarantee proved here.
