# Norm of an element of an algebra

Let $R$ be a commutative ring with identity, and let $A$ be an associative unital $R$-algebra; multiplication in $A$ need not be commutative. The structure map $R\to A$ takes values in the center. The *algebra norm* is the homomorphism of multiplicative monoids $N_{A/R}:A\to R$ given by

$$
N_{A/R}(a)=\det_R(x\mapsto ax).
$$

Here the determinant is computed on the underlying $R$-module $A$: it is the matrix determinant in a finite basis, with value $1$ by convention if the module admits no finite basis.

## Sources

- The Stacks Project, revision 58aa52616ac4dd2abbe09658e4f090f126371076, Fields, Definition 9.20.1, norm for a finite extension of fields; the general algebra and default determinant are not in that definition, <https://stacks.math.columbia.edu/tag/0BIF>.
- J. S. Milne, *Fields and Galois Theory*, v5.10 (September 2022), <https://www.jmilne.org/math/CourseNotes/FT.pdf>, Chapter 5, p. 82, definition before Example 5.43, for finite field extensions.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [Algebra.norm](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Norm/Defs.lean#L60 "Algebra.norm"), [Algebra.norm_eq_matrix_det](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Norm/Defs.lean#L81 "Algebra.norm_eq_matrix_det"), [Algebra.norm_eq_one_of_not_exists_basis](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Norm/Defs.lean#L70 "Algebra.norm_eq_one_of_not_exists_basis").
