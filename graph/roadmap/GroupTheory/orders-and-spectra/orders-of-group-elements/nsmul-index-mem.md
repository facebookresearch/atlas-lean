# Multiplying by the index lands in a normal additive subgroup

Let $G$ be a group written additively, not necessarily commutative. Let $H$ be a [normal subgroup](../../group-basics/normal-subgroup.md) of $G$, so $x+h-x\in H$ for every $x\in G$ and $h\in H$. Write $d=[G:H]$ for the [index](../../group-basics/cosets-index-and-normality/subgroup-index.md), the number of left cosets of $H$ if there are finitely many and $0$ otherwise. For every $g\in G$,

$$
dg\in H.
$$

Here $dg$ is the sum of $d$ copies of $g$. For infinitely many cosets the statement reads $0\in H$.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: `AddSubgroup.nsmul_index_mem`, the additive theorem generated from [`Subgroup.pow_index_mem`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/OrderOfElement.lean#L1215-L1217); [index convention](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Index.lean#L52-L56); [use of the additive theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/IndexNSmul.lean#L83-L84).
