# A nontrivial normal subgroup of a nilpotent group meets the center nontrivially

Let $G$ be a [nilpotent](../../nilpotent-group.md) group and $N$ a [normal subgroup](../../../group-basics/normal-subgroup.md) of $G$ with $N \ne 1$. Then $N \cap Z(G) \ne 1$, where $Z(G)$ is the [center](../../../group-basics/group-center.md) of $G$.

The case $N = G$ is [the nontriviality of the center](../../nilpotent-group-nontrivial-center.md) of a nontrivial nilpotent group.

## Sources

- Keith Conrad, *Subgroup series I*, expository notes, <https://kconrad.math.uconn.edu/blurbs/grouptheory/subgpseries1.pdf> (copy read on 10 December 2026), Theorem 5.15(1), first assertion, p. 18.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Group.IsNilpotent.inf_center_ne_bot_of_normal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Nilpotent.lean#L874 "Group.IsNilpotent.inf_center_ne_bot_of_normal").
