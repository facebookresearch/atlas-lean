# Binary decoder

Interpret the row outcomes as a little-endian integer. A value
in $1,\ldots,N$ names the item one less than that value; zero or an unused value gives `none`.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §22.3, Proposition 22.3.1, pp. 416–417, for decoding valid singleton and empty-set responses. Returning no mark on unused labels is a convention here.
