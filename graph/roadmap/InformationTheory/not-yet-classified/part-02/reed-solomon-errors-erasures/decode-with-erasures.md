# Reed–Solomon decoding with erased positions

For evaluation points $a_i$, dimension
parameter $k$ and a received word, retain the positions in $S$ and ignore all other values.
Apply the Berlekamp–Welch key-equation decoder to the retained evaluations, with error budget
$\lfloor (|S|-k)/2\rfloor$ (zero if $|S|\lt k$). Its output is an optional message polynomial.
The key equations are solved by choosing a solution when one exists.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), draft dated August 26, 2025, §14.2, proof of Theorem 14.2.2, p. 292.
