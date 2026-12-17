# Integer table size bounds

For a nonnegative table $w$ on a finite alphabet, positive norm $W$, and natural scale $B$,
every rounded weight is between zero and $B$, so it fits in $\lceil\log_2(B+1)\rceil$ bits.
The sum of all rounded entries and their sum of squares are each at most $B^2$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §12.4, Exercise 12.13(2), p. 269; the exercise asks for polynomial-time soft decoding with positive real weights and suggests scaling and flooring; here each normalized floor is at most B, and both its table sum and its squared-norm sum are at most B².
