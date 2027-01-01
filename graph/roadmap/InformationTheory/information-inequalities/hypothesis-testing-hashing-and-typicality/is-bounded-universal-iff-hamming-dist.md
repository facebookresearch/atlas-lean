# Code distance and almost universal hashing

For $n\ge1$ hashes $h_i:D\to\Sigma$, write
$C(x)=(h_i(x))_i$. Given $0\le\varepsilon\le1$, the uniform-key probability of a collision
on each pair of distinct inputs is at most $\varepsilon$ if and only if the corresponding
words have Hamming distance at least $(1-\varepsilon)n$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), draft dated August 26, 2025, Definition 20.2.2 and Proposition 20.3.2, for the forward bound at $0<\varepsilon\le1$ and the reverse bound at $\varepsilon=1-\delta$ for relative distance $\delta$; the zero-collision endpoint is included here.
