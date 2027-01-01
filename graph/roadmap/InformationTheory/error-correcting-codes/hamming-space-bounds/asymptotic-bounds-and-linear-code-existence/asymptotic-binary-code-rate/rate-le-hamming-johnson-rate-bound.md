# Hamming and Johnson bound on the rate of binary codes

Let $C_0,C_1,\dots$ be codes over an
alphabet of two letters, of lengths $n_i\to\infty$, such that any two distinct words of $C_i$ differ
in at least $d_i$ positions. If the rates $\log_2|C_i|/n_i$ tend to $R$ and the relative distances
$d_i/n_i$ tend to $\delta$, then

$$R\le\min\bigl(1-H(\delta/2),\;1-H(J(\delta))\bigr),$$

where $H$ is the binary entropy in bits and $J(\delta)=\frac12\bigl(1-\sqrt{1-2\delta}\bigr)$ is the
binary Johnson radius, with the square root read as $0$ for $\delta>1/2$. An empty code counts as a
code of rate $0$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, with $q=2$: §4.1, Proposition 4.1.1, p. 74, and §8.1, Theorem 8.1.1, pp. 161–163, for families of codes as in §1.8, Definition 1.8.1, p. 22. The form with lower bounds $d_i$ on the distances, with lengths that merely tend to infinity, and the case $\delta>1/2$, are derived here.
