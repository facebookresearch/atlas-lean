# Normalized floor weights

For a nonnegative real table $w$ of positive norm $W$ and natural scale $B$, the new integer
entry is $\lfloor Bw_{i,a}/W\rfloor$. At zero norm use the all-zero table (division by zero in
Lean is zero).

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §12.4, Exercise 12.13(2), p. 269; the exercise asks for polynomial-time soft decoding with positive real weights and suggests scaling and flooring; the rounding rule here divides by the full Euclidean norm before flooring at scale B; the zero table stays zero.
