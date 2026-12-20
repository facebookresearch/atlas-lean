# Explicit exponential saving against the degree-squared bound

For every sufficiently large length $n$, let $G$ be the binary Hamming graph with distinct
vertices adjacent at distance strictly below $\lfloor n/5\rfloor$, let $\Delta$ be its maximum
degree, and put $b=\lfloor n/10\rfloor-1$. Its ordered triangle count is at most
$10^{19}2^n\Delta^2\theta^b$, where $\theta=10^{10}/(7^7\,128^2)<1$. The bound holds
across all residue classes of $n$, not only along multiples of ten.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §4.5, Exercise 4.10(3), pp. 90–91 asks for a big-O saving for unordered triangles. The explicit exponential factor for ordered triangles and the treatment of all residues of $n$ with a floored cutoff are proved here.
