# Boundary-bit encoding

For $t$ forthcoming colors $w$, with current color $c$ and current boundary flag $b$, write
the next color only if $b$ is true. Update the flag from the observed colors. Applied from a
known start to a possible word, its length counts precisely the boundary departures.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.12, p. 131, asks for the optimal rate without specifying a code. Here the encoder emits only on departures from boundary states and counts their number.
