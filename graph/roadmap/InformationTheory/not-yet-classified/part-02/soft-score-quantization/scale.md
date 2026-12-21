# Explicit rounding scale

For $n$ positions and slack $\varepsilon>0$, take $B=1+\lceil n/\varepsilon\rceil$. This is
positive even for $n=0$ and is at most $n/\varepsilon+2$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §12.4, Exercise 12.13(2), p. 269; the exercise asks for polynomial-time soft decoding with positive real weights and suggests scaling and flooring; the scale chosen here is 1+⌈n/ε⌉, positive even at length zero.
