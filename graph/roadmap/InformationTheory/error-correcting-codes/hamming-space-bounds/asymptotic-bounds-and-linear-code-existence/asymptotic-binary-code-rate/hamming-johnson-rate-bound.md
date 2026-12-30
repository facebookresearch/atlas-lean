# Minimum of the Hamming and Johnson rate bounds

For a real number $\delta$, the smaller of
the Hamming rate $1-H(\delta/2)$ and the Johnson rate $1-H(J(\delta))$, where $H$ is the binary
entropy in bits and $J(\delta)=\frac12\bigl(1-\sqrt{1-2\delta}\bigr)$. For $0\le\delta\le1/2$, both
numbers bound the asymptotic rate of binary codes of relative distance $\delta$, so the smaller one
does. For every $\delta\ge0$ the smaller one is the Johnson rate, which is $0$ by convention for
$\delta>1/2$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, with $q=2$: §4.1, Proposition 4.1.1, p. 74, and §8.1, Theorem 8.1.1, p. 161, for the two bounds. The minimum is taken here; the source remarks after Theorem 8.1.1 that the second bound is the tighter one.
