# A common fair bit raises the strength by one

Fix a field $E$ with $m$ binary linear coordinates $\phi$. For $s\ge0$, any $n$ distinct labels
in $E$, now including zero if desired, may be sampled with $sm+1$ independent seed bits. Index
the seed by an optional feature coordinate: `none` holds a shared fair bit and `some` holds one
of the $sm$ ordinary bits. Prepending a constant one to every feature vector adds the shared
bit to every output. Every assignment on $h\le2s+1$ distinct positions has exactly
$2^{sm+1-h}$ preimages, hence probability $2^{-h}$. Here $h\le sm+1$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §5.4, Exercise 5.11(4)–(5), p. 105, and Exercise 5.15, p. 107; the former asks for the parity-augmented BCH bound, the latter for a sampling construction; here a shared fair bit gives exactly 2^(sm+1−h) seeds per h-bit pattern for h≤2s+1; distinct labels may now include zero.
