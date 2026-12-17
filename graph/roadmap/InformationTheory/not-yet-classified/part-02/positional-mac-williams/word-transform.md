# Character expansion of one transformed word

Let $w$ be any binary word on a finite coordinate set and $X_i,Y_i$ elements of a commutative
ring. In its positional product substitute $X_i+Y_i$ for each zero-bit factor and $X_i-Y_i$
for each one-bit factor. The result is the sum over all binary words $v$ of their original
positional products times $(-1)^{w\cdot v}$, using the binary dot product as a bit exponent.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §2.7, Exercise 2.36(1), p. 51. It asks for the wordwise character expansion with formal variables. Here it is proved for coordinate weights valued in an arbitrary commutative ring.
