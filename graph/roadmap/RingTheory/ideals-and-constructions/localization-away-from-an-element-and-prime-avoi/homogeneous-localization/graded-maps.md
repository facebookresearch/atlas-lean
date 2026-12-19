# The map between homogeneous localizations induced by a graded map

Let $A$ and $B$ be commutative rings with identity, each internally graded by the same commutative additive monoid with decidable equality. Let $h:A\to B$ be a unital ring homomorphism sending $A_i$ into $B_i$ for every degree $i$. Let $S\subseteq A$ and $T\subseteq B$ be multiplicative submonoids such that $h(s)\in T$ for every $s\in S$. The induced unital homomorphism on equal-degree fraction rings is

$$
 H_S(A)\longrightarrow H_T(B),\qquad a/s\longmapsto h(a)/h(s).
$$

Here $a,s$ belong to a common component and $s\in S$. The condition on denominators is containment, not $h^{-1}(T)=S$.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Constructions of Schemes, Lemma 27.11.1(2) and proof](https://stacks.math.columbia.edu/tag/01MY), the map on degree-zero rings for a positive-degree homogeneous element and its image. The pinned declaration allows general multiplicative submonoids and monoid gradings.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HomogeneousLocalization.map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/HomogeneousLocalization.lean#L669 "HomogeneousLocalization.map").
