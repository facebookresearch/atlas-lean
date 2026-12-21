# One binary constituent

For message dimension $k$ and block length $n$, `enc` is a binary encoder and `dec` maps
received length-$n$ words back to $k$ bits. Correction properties are separate hypotheses.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.13, p. 131. The setup specifies tensor encoders and Hamming codes. The separate encoder/decoder interface with correctness as a hypothesis is introduced here.
