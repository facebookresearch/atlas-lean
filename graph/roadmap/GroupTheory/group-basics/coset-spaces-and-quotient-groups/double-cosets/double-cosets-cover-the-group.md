# Double cosets indexed by the quotient cover the group

Let $H$ and $K$ be subgroups of a group $G$. Write $H\backslash G/K$ for the set of classes of elements of $G$ under the relation $x\sim y$ exactly when their [double cosets](the-set-of-two-sided-translates-of-an-element.md) $HxK$ and $HyK$ are equal. For each class $q$, write $r_q$ for its chosen representative in $G$. Then

$$
\bigcup_{q\in H\backslash G/K} H r_q K = G.
$$

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [double cosets](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/DoubleCoset.lean#L34-L45), [quotient](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/DoubleCoset.lean#L73-L86), [double coset of a chosen representative](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/DoubleCoset.lean#L108-L116) and [`DoubleCoset.iUnion_quotToDoubleCoset`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/DoubleCoset.lean#L166-L170).
