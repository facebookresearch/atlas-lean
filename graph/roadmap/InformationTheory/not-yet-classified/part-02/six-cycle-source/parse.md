# Parsing a fixed number of source symbols

Given the remaining horizon $t$, the current color $c$, and status $b$, consume one coded bit
at a boundary and none at an interior. Return the reconstructed color word and unconsumed
suffix, or `none` if a required coded bit is missing.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.12, p. 131, asks to compute the optimal rate. The fixed-horizon parser consuming a bit only at a boundary, with failure on a short input, is defined here.
