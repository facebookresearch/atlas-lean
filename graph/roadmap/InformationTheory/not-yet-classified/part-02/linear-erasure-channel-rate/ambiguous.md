# Ambiguous parity checks for an erasure set

For a finite field $F$, length $n$, and
$s$ erased positions $S$, this set comprises exactly those $h\times n$ field matrices with a
nonzero kernel word vanishing off $S$. Such a difference makes every transmitted kernel word
ambiguous on that mask, independently of its visible values.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.7(2), pp. 129–130, asks about failure for a given erasure mask and random generator. Here the bad event is instead a nonzero word in a check-matrix kernel supported on the mask, independent of the transmitted kernel word.
