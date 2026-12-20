# Classes of fractions with numerator and denominator in one component

Let $A$ be a commutative ring with identity, $S$ a multiplicative submonoid, and $(A_i)_{i\in D}$ any indexed family of subsets of $A$. Form representatives $(i,a,s)$ with $a,s\in A_i$ and $s\in S$. The **homogeneous localization** for this family is the set of equivalence classes obtained by identifying two representatives exactly when their fractions coincide in the ordinary localization $S^{-1}A$. Concretely,

$$
 (i,a,s)\sim(j,b,t)\quad\Longleftrightarrow\quad u(at-bs)=0\text{ for some }u\in S.
$$

The indices of the two representatives do not have to agree. This construction of a quotient set requires no grading laws on the subsets and does not assert that the quotient is a ring for an arbitrary family.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Algebra, §10.57](https://stacks.math.columbia.edu/tag/00JM), the paragraphs defining the degree-zero fractions away from a positive-degree element and, immediately before Lemma 10.57.5, at a homogeneous prime on Proj. The pinned quotient-set construction does not require that special grading or those denominator sets.
- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Algebra, §10.9, Localization](https://stacks.math.columbia.edu/tag/00CM), the equivalence relation in the ordinary localization, including the additional multiplier from the denominator set.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HomogeneousLocalization](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/HomogeneousLocalization.lean#L278 "HomogeneousLocalization").
