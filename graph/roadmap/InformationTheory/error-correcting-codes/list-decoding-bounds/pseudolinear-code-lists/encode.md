# Pseudolinear encoder including its zero label

Fix a field, one vector $h_j\in F^r$
for each ordinary label $j$, and an $n\times r$ matrix $A$. The extra label `none` is encoded
as zero, and `some j` as $Ah_j$. Distinct labels are not required to have distinct outputs.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §7.6, Exercise 7.11, p. 154 (augmented column table).
