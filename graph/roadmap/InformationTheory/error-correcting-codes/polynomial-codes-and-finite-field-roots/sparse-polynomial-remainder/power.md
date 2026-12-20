# Counted binary modular power

For a monic polynomial modulus $f$ over a field, process the
bits of $e$ by squaring the current residue and, for a set bit, multiplying by the residue of
$X$. Both products are immediately reduced using monic division. The result is a pair: the
polynomial residue and the number of modular multiplications performed.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, Appendix D, §D.7, Lemma D.7.5, p. 538 (modular powering).
