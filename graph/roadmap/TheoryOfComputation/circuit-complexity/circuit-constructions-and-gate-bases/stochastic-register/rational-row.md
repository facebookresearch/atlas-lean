# Executable rational threshold directory

An input tree labels each decision by a natural numerator; the common positive denominator is
$d+1$. Numerators above it are clamped. The compiler keeps every branch and address-table row
in place, replacing $u$ by the integer quotient of $2^b\min(u,d+1)$ by $d+1$. The runtime
circuit therefore uses no real-number oracle. A family must supply its address and rational
parameter directory uniformly; fixed-length existence alone is not such a generator.

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft, §20.2, Theorem 20.7 and its proof, pp. 407–408, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source describes dyadic approximation; the integer compiler from supplied numerator trees with denominator $d+1$ is defined here.
