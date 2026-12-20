# A bound from the subgroup index

Let $G$ be a group, let $H\le G$ have finite index $d$ (the number of its right cosets), and let $S$ be a finite subset generating $G$ as a group. There exists a finite subset $T$ of $H$ which generates $H$ as a group and satisfies $|T|\le d\,|S|$. Normality of $H$ is not required.

If $S$ is empty and generates $G$, then both $G$ and $H$ are trivial. Taking $T$ empty generates $H$ and gives $|T|=0=d\,|S|$.

Source: Mathlib, [`Subgroup.exists_finset_card_le_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Schreier.lean#L142 "Subgroup.exists_finset_card_le_mul").
