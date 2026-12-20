# Multiplicity-preserving extraction

Let $f$ be a nonzero polynomial over a finite
field of size $q$ with decidable equality. At each layer enumerate the roots of the normalized
greatest common divisor with $X^q-X$ and divide that layer out, stopping at one. Given a
budget of at least $\deg f$ layers, each $a$ in the base field occurs in the output exactly
as often as its multiplicity in $f$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, Appendix D, §D.7, Lemma D.7.8, p. 541 (correctness and outer iteration bound).
