# Forgetting the common degree gives an injection into the localization

Let $S$ be a multiplicative submonoid of a commutative ring $A$ with identity, and fix any indexed family of subsets $(A_i)_{i\in D}$. Consider classes of triples $(i,a,s)$ with $a,s\in A_i$ and $s\in S$, where equality of classes is equality of the associated ordinary fractions. The function from these classes to $S^{-1}A$ sending the class of $(i,a,s)$ to $a/s$ is injective. It need not exhaust $S^{-1}A$; it is the function on classes, not the function on triples, that is asserted to be injective.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Algebra, Lemma 10.57.3(6) and its proof](https://stacks.math.columbia.edu/tag/00JP), the inclusion of the degree-zero subring in the localization away from a homogeneous element of positive degree. The pinned injection also applies before imposing any grading axioms.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HomogeneousLocalization.val_injective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/HomogeneousLocalization.lean#L309 "HomogeneousLocalization.val_injective").
