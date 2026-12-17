# Two observations determine an affine hash seed

Over a field $F$, fix distinct inputs
$x$ and $z$. Sending a seed $(a,b)$ to the two values $(ax+b,az+b)$ gives a bijection from
$F^2$ to itself. The slope is unrestricted, including zero when both outputs coincide.

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft, Definition 8.10 and Theorem 8.11, p. 153, <https://theory.cs.princeton.edu/complexity/book.pdf>. The book draws two uniform elements of the field of order $2^n$ and uses the affine map $x\mapsto ax+b$ to obtain pairwise-uniform outputs. The observation equivalence for arbitrary fields, including infinite fields, is proved here.
