# Integer input to the oracle

For a nonnegative table $w$, $k\ge1$, and $\varepsilon>0$, use normalized floor weights at
$B=1+\lceil n/\varepsilon\rceil$ when $k\ge2$. At $k=1$ the required score threshold is zero:
use the indicator of strictly positive entries, so a tiny positive entry need not survive flooring.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §12.4, Exercise 12.13(2), p. 269; the exercise asks for polynomial-time soft decoding with positive real weights and suggests scaling and flooring; here k≥2 uses normalized floors, while k=1 uses support indicators to preserve strictly positive scores.
