# A surjective structure map makes an algebra epi

Let $A$ be a unital associative algebra over a commutative semiring $R$ with identity. If every element of $A$ is the image of a scalar under $R\to A$, then the multiplication map $A\otimes_R A\to A$ is injective. The hypothesis is surjectivity of the given structure map, not merely generation of $A$ by finitely many elements.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 04VT](https://stacks.math.columbia.edu/tag/04VT), Lemma 10.107.6, beginning of the proof for commutative rings. The broader semiring version with the tensor formulation is the pinned theorem.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.isEpi_of_surjective_algebraMap](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Epi.lean#L50 "Algebra.isEpi_of_surjective_algebraMap").
