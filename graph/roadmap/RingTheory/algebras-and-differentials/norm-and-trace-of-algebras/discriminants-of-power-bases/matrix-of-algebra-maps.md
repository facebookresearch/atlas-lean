# The matrix of a family evaluated by algebra maps

Let $B$ and $C$ be commutative unital algebras over a commutative ring $A$ with identity. Given $b:I\to B$, form the matrix $H$ over $C$ with row set $I$ and column set $\operatorname{Hom}_{A\text{-alg}}(B,C)$ by setting

$$H_{i,\sigma}=\sigma(b_i).$$

The columns range over all unital $A$-algebra homomorphisms, whether or not they are injective. Neither index set is required to be finite.

## Sources

- J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), v3.08 (19 July 2020), Proposition 2.26 and its proof, p. 34, for the matrix of field embeddings on a finite basis, with the two index roles transposed. The pinned construction also accepts general algebra maps and arbitrary families.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.embeddingsMatrix](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Trace/Basic.lean#L405 "Algebra.embeddingsMatrix").
