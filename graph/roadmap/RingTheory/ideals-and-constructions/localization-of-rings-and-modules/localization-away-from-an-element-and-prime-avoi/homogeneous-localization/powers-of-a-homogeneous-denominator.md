# Representing an element away from one homogeneous denominator

Let $A=\bigoplus_{i\in D}A_i$ be an internally graded commutative ring with identity, where $D$ is a commutative additive monoid with decidable equality. Fix $d\in D$ and $f\in A_d$. Write $A_{(f)}$ for the classes of equal-degree fractions in $A[1/f]$, using powers of $f$ as denominators. For each $z\in A_{(f)}$ there are $n\in\mathbb N$ and $a\in A_{nd}$ such that $z$ is the class of $a/f^n$. Here $nd$ is the sum of $n$ copies of $d$, also for $n=0$. The assertion is existence of a representative, not uniqueness of $n$ or $a$; neither $d\ne0$ nor $f\ne0$ is assumed.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Algebra, §10.57, paragraph following Definition 10.57.1](https://stacks.math.columbia.edu/tag/00JM), the description of fractions with numerator in degree $nd$ for positive degree in a nonnegative integer grading.
- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Constructions of Schemes, Lemma 27.8.6 and proof](https://stacks.math.columbia.edu/tag/01MA), the representative used on a positive-degree standard open; the pinned statement is not restricted to a standard open or to positive degree.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HomogeneousLocalization.Away.mk_surjective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/HomogeneousLocalization.lean#L615 "HomogeneousLocalization.Away.mk_surjective").
