# Length of a truncated residue class

In a Fourier register of length $M$, the positions $a,a+r,a+2r,\ldots$ strictly below $M$ have
this count when $0\le a\lt r\le M$. The natural difference $M-1-a$ is truncated at zero and the
division by $r$ is floor division. The count can depend on the offset if $r$ does not divide $M$.

## Sources

- Sanjeev Arora and Boaz Barak, [*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf), web draft of 8 January 2007, §20.7.2, pp. 426–427, register table and Lemma 20.22, equation (7). The draft uses a ceiling independent of the offset; this definition counts the actual fiber.
