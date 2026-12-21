# Correction of a single bad inner row

For any message array $x$ in a product step, if the outer constituent corrects one bit and
at most one inner row output differs from its transmitted message, every decoded column is
correct. The erroneous row itself may be wrong at any number of column positions.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.13(3), p. 131. The row-then-column decoder is specified in the question. The fact that a single arbitrarily corrupted row cannot spoil a column is proved here from the outer correction guarantee.
