# Pairwise independence with two field elements of randomness

Let $F$ be a finite
field of size $q$, with decidable equality. Pick $(a,b)$ uniformly among the $q^2$ ordered
pairs of field elements and evaluate $h(x)=ax+b$. At any two distinct inputs every specified
ordered pair of outputs has probability $1/q^2$, even if those outputs are equal.

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft, Definition 8.10 and Theorem 8.11, p. 153, <https://theory.cs.princeton.edu/complexity/book.pdf>. The book draws two uniform elements of the field of order $2^n$ and uses the affine map $x\mapsto ax+b$ to obtain pairwise-uniform outputs. Pairwise independence with exact probability $1/q^2$ for an arbitrary finite field of order $q$, not only $2^n$, is proved here.
