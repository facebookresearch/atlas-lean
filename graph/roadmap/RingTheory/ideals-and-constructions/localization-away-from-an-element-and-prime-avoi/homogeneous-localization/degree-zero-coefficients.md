# The coefficient map from the degree-zero ring

Let $A=\bigoplus_{i\in D}A_i$ be an internally graded commutative ring with identity, where $D$ is a commutative additive monoid with decidable equality. Let $S$ be a multiplicative submonoid of $A$. Write $H_S(A)$ for the ring of classes represented by $a/s$ with $s\in S$ and $a,s$ in a common homogeneous component. Its coefficient map is the unital homomorphism

$$
 A_0\longrightarrow H_S(A),\qquad a\longmapsto a/1.
$$

Here both entries of the representative belong to $A_0$. No injectivity of this map, or regularity of the denominators, is required.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Constructions of Schemes, Lemma 27.8.10, proof](https://stacks.math.columbia.edu/tag/01ME), the canonical map from the degree-zero ring into a chart ring for a nonnegatively integer-graded ring. The displayed declaration allows any multiplicative submonoid in the stated monoid grading.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HomogeneousLocalization.fromZeroRingHom](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/HomogeneousLocalization.lean#L499 "HomogeneousLocalization.fromZeroRingHom").
