# Tamo–Barg message polynomial

The $j$th coefficient of the message is placed at
exponent $j+\lfloor j/r\rfloor$ for $0\le j\lt k$, skipping exponents congruent to $r$ modulo
$r+1$ for positive $r$. For $r=0$ the convention $\lfloor j/0\rfloor=0$ places it at exponent $j$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §19.5, (19.8)–(19.10), pp. 385–386. For positive locality r the construction skips exponents congruent to r modulo r+1. The index j+⌊j/r⌋ implements these powers here; the r=0 branch is only a formal convention.
