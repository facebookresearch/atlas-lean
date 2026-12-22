# Decoded-message channel of the whole iteration

For a supplied factor schedule $H$, independent flip law $p$, offset $t$, and transmitted
information array, return the PMF of the final decoded array. At the bottom use seven BSC
bits; each higher step uses independent copies of the preceding channel on encoded rows,
then decodes columns. This describes the channel law without constructing any Hamming codes.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.13(3), p. 131.
