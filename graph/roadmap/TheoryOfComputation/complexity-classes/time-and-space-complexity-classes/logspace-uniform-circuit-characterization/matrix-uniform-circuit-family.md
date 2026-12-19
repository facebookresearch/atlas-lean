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

On valid queries the space bound is $O(\log(n+2))$, since they contain
$1^n$ and only a fixed number of logarithmic-length indices. Use a read-only
input with the head confined to the input and its end markers. The space
bound applies to all writable tapes, including the textbook model's
read/write output tape.

The textbook's implicit description convention uses two fixed decision
tests. Given $1^n$ and a positive binary index $j$, the first decides
whether $j$ is at most the length of the description of $C_n$; the second
decides whether $j$ is in range and bit $j$ is $1$. Both tests must be
decidable in logarithmic space in the query input length.
On such encodings the short fields above can be obtained with these tests;
conversely, the fields determine the length and each bit. These queries
specify a labelled directed graph without writing or retaining the full
matrix. The separate definition of [log-space uniform circuit families](../uniform-circuit-family.md)
uses a transducer whose output decodes to an ordered list of gate records.

## Depends on

- [Boolean circuits in the adjacency-matrix representation](matrix-encoded-boolean-circuit.md)
- [Polynomial time in the textbook multitape model](textbook-multitape-polynomial-time.md)

## Sources

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*,
  Cambridge University Press, 2009, [Chapter 6](https://doi.org/10.1017/CBO9780511804090.009),
  §6.2.1, Definition 6.14, and [Chapter 4](https://doi.org/10.1017/CBO9780511804090.007),
  Definition 4.16 (implicit description); [web draft of 2007-01-08](https://theory.cs.princeton.edu/complexity/book.pdf),
  Figure 4.1 and Definition 4.1 (space accounting), Definition 4.14 (bit
  and length tests), and Definition 6.5 (the size, type and edge queries).
