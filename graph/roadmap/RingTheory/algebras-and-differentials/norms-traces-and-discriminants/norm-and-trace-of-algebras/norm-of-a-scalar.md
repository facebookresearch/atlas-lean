# Norm of a base scalar in an algebra with a finite basis

Let $R$ be a commutative ring with identity and $A$ an associative unital $R$-algebra with central structure map $\iota:R\to A$. If $(e_i)_{i\in I}$ is an $R$-basis of $A$ with $I$ finite, then for every $c\in R$,

$$
N_{A/R}(\iota(c))=c^{|I|}.
$$

There is no commutativity assumption on $A$. The exponent is the size of the specified basis, including zero for an empty basis; a zeroth power is $1$.

## Sources

- J. S. Milne, *Fields and Galois Theory*, v5.10 (September 2022), <https://www.jmilne.org/math/CourseNotes/FT.pdf>, Chapter 5, Example 5.43(b), p. 82, for finite field extensions, not arbitrary algebras.
- The Stacks Project, revision 58aa52616ac4dd2abbe09658e4f090f126371076, Fields, paragraph after Definition 9.20.1, field case, <https://stacks.math.columbia.edu/tag/0BIE>.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [Algebra.norm_algebraMap_of_basis](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Norm/Defs.lean#L86 "Algebra.norm_algebraMap_of_basis").
