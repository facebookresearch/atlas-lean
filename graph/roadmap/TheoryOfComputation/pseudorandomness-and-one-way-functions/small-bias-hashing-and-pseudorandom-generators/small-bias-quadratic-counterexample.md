# Small parity bias does not fool inner product modulo two

Take two $n$-bit inputs
with $n>0$ and retain just those pairs whose binary inner product is one. The uniform law on
these pairs has bias $1/(2^n-1)$ in absolute value on every nonconstant parity. The quadratic
itself is one with certainty instead of with its uniform probability $(1-2^{-n})/2$.
The support of the second input indexes its bits.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition, §6.3, Proposition 6.29, p. 152, and §6.5, Example 6.47, p. 160. The exact finite bias and uniform acceptance sharpen the estimates in Example 6.47.
