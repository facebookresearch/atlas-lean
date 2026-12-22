# One check matrix works for every transmitted codeword

For any probability law $\nu$
on additive length-$n$ binary noise, a finite candidate set $T$, and $h$ rows, there is a
single matrix with kernel dimension at least $\max\{n-h,0\}$ whose decoder has messagewise error
at most $\nu(T^c)+\max\{|T|-1,0\}/2^h$. Returning `none` counts as an error. The same independent
noise law is used for every codeword; within a noise word no independence is required.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.4, p. 129, asks about the BSC. The finite bound for arbitrary additive noise, using one matrix for every transmitted kernel word and allowing dependencies within the noise, is proved here.
