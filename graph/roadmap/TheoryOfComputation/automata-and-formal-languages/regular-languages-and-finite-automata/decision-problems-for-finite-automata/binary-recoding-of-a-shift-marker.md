# Binary recoding of a shift marker

Let $A = \{a_1,\ldots,a_m\}$ be an alphabet of $m \ge 1$ letters and let $c \notin A$ be a marker.
Write $b^n$ for $n$ copies of a letter $b$. Define $\varphi : (A \cup \{c\})^* \to \{0,1\}^*$
by concatenating the following blocks, with the empty word mapped to itself:

$$
\varphi(c) = 0^{m+1}, \qquad \varphi(a_i) = 1^i 0^{m-i} 1 \quad (1 \le i \le m).
$$

Each block for a letter of $A$ starts and ends with $1$. For a nonempty word $x$ over $A$
and an integer $n \ge 0$, the longest all-zero suffix of $\varphi(xc^n)$ and the longest
all-zero prefix of $\varphi(c^n x)$ are both $0^{(m+1)n}$, the empty word when $n=0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Endrullis, J. Shallit and T. Smith, "Undecidability and finite automata", in *Developments in Language Theory (DLT 2017)*, Lecture Notes in Computer Science 10396, pp. 160–172, Springer, 2017, doi:10.1007/978-3-319-62809-7_11; read in arXiv:1702.01394v2, Section 4, proof of Theorem 6, p. 7.
