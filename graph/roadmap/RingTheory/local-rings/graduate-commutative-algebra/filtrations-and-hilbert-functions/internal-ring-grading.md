# Internal grading of a semiring

Let $A$ be a semiring with identity and $D$ an additive monoid with decidable equality. Given additive submonoids $A_i\subseteq A$ indexed by $i\in D$, an *internal grading* consists of a decomposition map inverse to summation

$$
\bigoplus_{i\in D} A_i\longrightarrow A,
$$

with $1\in A_0$ and $xy\in A_{i+j}$ whenever $x\in A_i$ and $y\in A_j$. Thus the decomposition records the unique finitely supported family of components with a given sum. Neither multiplication in $A$ nor addition in $D$ is required to be commutative.

## Sources

- The Stacks Project, *Commutative Algebra*, [§10.56, opening definition, for a commutative ring graded by the nonnegative integers](https://stacks.math.columbia.edu/tag/00JL), revision 58aa52616ac4dd2abbe09658e4f090f126371076.
- C. Huneke, [*Commutative Algebra III*](https://home.adelphi.edu/~bstone/commalg-notes/commalg-3/algebra-notes-iii.pdf), notes by A. Banerjee, A. De Stefani and B. Stone, 16 April 2013, Chapter 1, p. 1, opening paragraph, for that ring convention.
- Pinned Mathlib: [GradedRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/Basic.lean#L65 "GradedRing"), for the full statement above.
