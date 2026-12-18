# Tagged binary encoder

For an $n$-bit word $x$ and threshold $r$, output false followed by the fixed-width dictionary
index when $x$ is inside the ball. Otherwise output true followed by its $n$ original bits.
Rank the dictionary entries by their binary integer addresses, in increasing order.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.10, p. 130, hints at separating typical and atypical inputs. The one-bit tag, ordered dictionary rank and raw escape payload are the specific construction here.
