# Distinct quotient classes give disjoint double cosets

Let $H$ and $K$ be subgroups of a group $G$. Write $H\backslash G/K$ for the set of classes of elements of $G$ under the relation $x\sim y$ exactly when their [double cosets](the-set-of-two-sided-translates-of-an-element.md) $HxK$ and $HyK$ are equal. For each class $q$, write $r_q$ for its chosen representative in $G$. For all $a,b\in H\backslash G/K$ with $a\ne b$,

$$
H r_a K\cap H r_b K=\varnothing.
$$

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [double cosets](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/DoubleCoset.lean#L34-L45), [quotient](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/DoubleCoset.lean#L73-L86), [double coset of a chosen representative](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/DoubleCoset.lean#L108-L116) and [`DoubleCoset.disjoint_out`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/DoubleCoset.lean#L160-L164).
