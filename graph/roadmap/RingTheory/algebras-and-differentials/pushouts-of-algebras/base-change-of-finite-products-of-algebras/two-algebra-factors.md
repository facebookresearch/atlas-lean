# Base change of a binary algebra product

Let $R$ and $S$ be commutative semirings, with $S$ an $R$-algebra. Let $A$ be a unital associative semiring with compatible $R$- and $S$-algebra structures: restricting its $S$-scalars along $R\to S$ gives its specified $R$-scalars. Let $B$ and $C$ be unital associative $R$-algebras. The algebras $A,B,C$ need not have commutative multiplication.

The projections to $B$ and $C$ induce the $S$-algebra isomorphism

$$\theta_{B,C}:A\otimes_R(B\times C)\;\xrightarrow{\ \sim\ }\;(A\otimes_R B)\times(A\otimes_R C).$$

The map takes the coordinates in the displayed order: the first projection keeps $B$, the second keeps $C$. Neither factor is assumed free or flat over $R$.

## Sources

- J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), v3.08 (19 July 2020), Chapter 1, p. 22, proof of Theorem 1.15, for the special module calculation obtained by tensoring a finite Chinese-remainder product of quotient rings. The binary comparison for arbitrary algebra factors above is the pinned statement.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Algebra.TensorProduct.prodRight](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/TensorProduct/Pi.lean#L79 "Algebra.TensorProduct.prodRight").
