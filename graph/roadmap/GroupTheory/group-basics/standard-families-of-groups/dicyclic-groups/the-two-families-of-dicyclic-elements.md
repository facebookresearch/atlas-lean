# Dicyclic group

For a nonnegative integer $n$, the dicyclic group $Q(n)$ has elements of two distinct forms, $a_i$ and $xa_i$. The index $i$ ranges over integers modulo $2n$, or over all integers if $n=0$. The identity is $a_0$, and the four products are

$$
\begin{aligned}
a_i a_j &= a_{i+j},             & a_i(xa_j) &= xa_{j-i},\\
(xa_i)a_j &= xa_{i+j},          & (xa_i)(xa_j) &= a_{n+j-i}.
\end{aligned}
$$

The inverses are $a_i^{-1}=a_{-i}$ and $(xa_i)^{-1}=xa_{n+i}$.

Not part of the definition: the family includes the endpoints $Q(0)$, isomorphic to the infinite dihedral group, and $Q(1)$, cyclic of order four. For every positive $n$ the order is $4n$.

Source: Mathlib, [carrier](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Quaternion.lean#L50 "QuaternionGroup") and [group operations](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Quaternion.lean#L90 "QuaternionGroup.instGroup"); the four multiplication rules and identity ([first–first](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Quaternion.lean#L113 "QuaternionGroup.a_mul_a"), [first–second](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Quaternion.lean#L117 "QuaternionGroup.a_mul_xa"), [second–first](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Quaternion.lean#L121 "QuaternionGroup.xa_mul_a"), [second–second](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Quaternion.lean#L125 "QuaternionGroup.xa_mul_xa"), [identity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Quaternion.lean#L132 "QuaternionGroup.one_def")); the endpoint and order results ([the zero parameter](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Quaternion.lean#L150 "QuaternionGroup.quaternionGroupZeroEquivDihedralGroupZero"), [cardinality for a positive parameter](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Quaternion.lean#L173 "QuaternionGroup.card"), [cyclicity at one](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Quaternion.lean#L216 "QuaternionGroup.quaternionGroup_one_isCyclic")).
