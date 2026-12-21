# Trace of a base scalar in a finite free commutative algebra

Let $A$ be a commutative algebra over a commutative ring $R$, both with identity, and let $\iota:R\to A$ be its structure map. Suppose that $(e_i)_{i\in I}$ is an $R$-basis of $A$ with $I$ finite. The trace of any scalar $c\in R$ is

$$
\operatorname{Tr}_{A/R}(\iota(c))=|I|\,c,
$$

where the right side is the sum of $|I|$ copies of $c$ in $R$.

## Sources

- J. S. Milne, *Fields and Galois Theory*, v5.10 (September 2022), <https://www.jmilne.org/math/CourseNotes/FT.pdf>, Chapter 5, Example 5.43(b), p. 82, for a finite extension of fields and $|I|$ its degree; not the general ring statement.
- The Stacks Project, revision 58aa52616ac4dd2abbe09658e4f090f126371076, Fields, paragraph after Definition 9.20.1, field case, <https://stacks.math.columbia.edu/tag/0BIE>.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [Algebra.trace_algebraMap_of_basis](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Trace/Defs.lean#L90 "Algebra.trace_algebraMap_of_basis").
