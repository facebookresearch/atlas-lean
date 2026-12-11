# Evaluating a power basis gives a transposed Vandermonde matrix

Let $A$ be a commutative ring with identity and let $B$ and $C$ be commutative unital $A$-algebras. Suppose $B$ has an $A$-power basis with generator $u$ and length $n$, whose $i$th member is $u^i$ for $0\leq i<n$. Choose a bijection $j\mapsto h_j$ from these $n$ indices onto all $A$-algebra maps $B\to C$. Set $v_j=h_j(u)$ and let $V(v)$ be the Vandermonde matrix with entry $v_j^i$ in row $j$, column $i$. The square evaluation matrix, with the powers indexing its rows, satisfies

$$\big(h_j(u^i)\big)_{i,j}=V(v)^{\mathsf T}.$$

The bijection is given as a hypothesis; its existence is not asserted for every $C$.

## Sources

- J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), v3.08 (19 July 2020), proof of Proposition 2.34, p. 37, for a field power basis in characteristic zero.
- Reed College, [*Math 361: Discriminants*](https://people.reed.edu/~davidp/361/lectures/03wed.pdf), Wednesday of Week 3, PDF of 8 February 2023, proof of Theorem 1, p. 3, for a number field; the displayed matrix there has embeddings as rows. Mathlib’s formula also applies to commutative rings under the stated indexing hypothesis.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.embeddingsMatrixReindex_eq_vandermonde](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Trace/Basic.lean#L424 "Algebra.embeddingsMatrixReindex_eq_vandermonde").
