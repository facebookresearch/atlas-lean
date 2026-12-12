# Adjacency-matrix logspace uniformity

Let $(C_n)_{n\ge 0}$ be a family of single-output Boolean circuits with $n$
numbered inputs for $C_n$. Write $m_n$ for the number of vertices of $C_n$.
The family is *logspace-uniform* in the adjacency-matrix representation
when $m_n$ is bounded by a polynomial in $n$ and the following queries
can be answered in logarithmic work space in Arora and Barak's multitape
model. Their inputs are the read-only unary length word $1^n$ and the
indicated binary indices:

- $\mathrm{SIZE}(n)$ returns $m_n$ in binary.
- $\mathrm{TYPE}(n,i)$ returns the complete label of vertex $i$ for
  $0\le i<m_n$.
- $\mathrm{EDGE}(n,i,j)$ returns whether there is a wire **from** vertex $i$
  **to** vertex $j$, for $0\le i,j<m_n$.

An out-of-range index may be rejected. On valid queries the space bound is
$O(\log(n+2))$, since they contain the unary word and only a fixed number
of logarithmic-length indices. Equivalently one can ask for the length of
the description and for any one bit at a valid index. Uniformity does not
require storing the whole matrix within that space bound, and the bound
is not measured against the length of a binary numeral for $n$. Here the
queries specify a labelled directed graph. The separate definition of
[log-space uniform circuit families](../uniform-circuit-family.md) uses a
transducer whose output decodes to an ordered list of gate records.

## Depends on

- [Boolean circuits in the adjacency-matrix representation](matrix-encoded-boolean-circuit.md)
- [Polynomial time in the textbook multitape model](textbook-multitape-polynomial-time.md)

## Sources

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*,
  Cambridge University Press, 2009, [Chapter 6](https://doi.org/10.1017/CBO9780511804090.009),
  §6.2.1, Definition 6.14; [web draft of 2007-01-08](https://theory.cs.princeton.edu/complexity/book.pdf),
  Definitions 4.14 (bit and length tests) and 6.5 (the size, type and edge
  queries). A bit test and the end test suffice to return the short fields;
  in the other direction the fields and the indices determine any
  requested bit and the description length.
