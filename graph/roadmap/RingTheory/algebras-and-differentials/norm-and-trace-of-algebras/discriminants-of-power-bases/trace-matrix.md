# The trace matrix of an indexed family

Let $A$ be a commutative ring with identity, $B$ a commutative unital $A$-algebra, and $(b_i)_{i\in I}$ any family in $B$. Its **trace matrix** has rows and columns indexed by $I$. The entry in row $i$ and column $j$ is

$$T_{ij}=\operatorname{Tr}_{B/A}(b_i b_j).$$

Here the trace of $y\in B$ is the linear trace of multiplication by $y$ on the $A$-module $B$, with the convention that the trace is zero if this module has no finite basis. The definition of the matrix does not require $I$ to be finite or the family to be a basis.

## Sources

- J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), v3.08 (19 July 2020), Chapter 2, “Discriminants,” p. 33, matrix in the display preceding Lemma 2.23, for a rank-sized family in a finite free algebra. The arbitrary index set and total trace convention are from Mathlib.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.traceMatrix](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Trace/Basic.lean#L338 "Algebra.traceMatrix").
