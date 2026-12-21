# Trace of an element of a commutative algebra

Let $R$ and $A$ be commutative rings with identity and let $A$ be an $R$-algebra. The *algebra trace* is the $R$-linear map $\operatorname{Tr}_{A/R}:A\to R$ which takes $a$ to the trace of left multiplication $m_a:x\mapsto ax$ on the $R$-module $A$. For a finite $R$-basis of $A$, this is the sum of the diagonal entries of the matrix of $m_a$. The convention for a module admitting no finite basis is that the linear trace is zero.

## Sources

- The Stacks Project, revision 58aa52616ac4dd2abbe09658e4f090f126371076, Fields, Definition 9.20.1, for the trace of a finite extension of fields, not the arbitrary-algebra convention, <https://stacks.math.columbia.edu/tag/0BIF>.
- J. S. Milne, *Fields and Galois Theory*, v5.10 (September 2022), <https://www.jmilne.org/math/CourseNotes/FT.pdf>, Chapter 5, p. 82, definition before Example 5.43, for finite field extensions.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [Algebra.trace](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Trace/Defs.lean#L69 "Algebra.trace"), [Algebra.trace_eq_matrix_trace](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Trace/Defs.lean#L85 "Algebra.trace_eq_matrix_trace"), [Algebra.trace_eq_zero_of_not_exists_basis](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Trace/Defs.lean#L79 "Algebra.trace_eq_zero_of_not_exists_basis").
