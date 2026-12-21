# The seed count of a pairwise-independent family is a multiple of the output-pair count

Let $K$ and $Y$ be finite nonempty sets, with decidable equality on $Y$. A uniformly sampled
seed in $K$ selects a function $X\to Y$; assume the two outputs at any distinct inputs are
uniform on $Y^2$. If $X$ contains two distinct points then $|Y|^2$ divides $|K|$ and is at
most $|K|$.

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft, Definition 8.10 and Theorem 8.11, p. 153, <https://theory.cs.princeton.edu/complexity/book.pdf>. The book draws two uniform elements of the field of order $2^n$ and uses the affine map $x\mapsto ax+b$ to obtain pairwise-uniform outputs. Divisibility of the seed count for arbitrary uniform finite families is proved here; the text does not assert this optimality criterion.
