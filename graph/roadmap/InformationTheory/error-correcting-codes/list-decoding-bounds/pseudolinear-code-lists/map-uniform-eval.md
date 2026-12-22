# Jointly uniform evaluations on independent columns

Over a finite field of size $q$,
let $h_j\in F^r$ be linearly independent vectors indexed by any finite type $J$. Sampling a
uniform $n\times r$ matrix $A$ makes the entire tuple $(Ah_j)_{j\in J}$ uniform on $(F^n)^J$:
every prescribed tuple has probability $q^{-n|J|}$. In particular the word outputs are uniform
and mutually independent on this family, with no assertion for a larger dependent family.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §7.6, Exercise 7.11(1), p. 154 asks for independent outputs at nonzero message columns of the specified check matrix. Here any supplied independent finite column family gives the exact uniform tuple mass $q^{-n|J|}$.
