# Z-group: a group whose Sylow subgroups are all cyclic

A group $G$ is a *Z-group* if, for every prime $p$, every Sylow $p$-subgroup of $G$ is cyclic. Here a Sylow $p$-subgroup is a maximal $p$-subgroup: a subgroup $P$ such that every $g \in P$ satisfies $g^{p^k} = 1$ for some $k \ge 0$, and that is contained in no larger subgroup with this property. The definition makes no finiteness assumption.

Not part of the definition: for a finite group the Sylow $p$-subgroups are the subgroups of order the largest power of $p$ dividing $|G|$; every cyclic group is a Z-group, and so is every finite group of squarefree order.

## Sources

- K. Conrad, *Semidirect products*, expository note, <https://kconrad.math.uconn.edu/blurbs/grouptheory/semidirect-product.pdf> (version dated 25 April 2026), Remark 10.3, p. 23, for finite groups all of whose Sylow subgroups are cyclic, and Theorem 10.2, p. 22, with Section 10, p. 21, for groups of squarefree order.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`IsZGroup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/ZGroup.lean#L39 "IsZGroup"), in `Mathlib.GroupTheory.SpecificGroups.ZGroup`; the instance for cyclic groups and [`IsZGroup.of_squarefree`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/ZGroup.lean#L57 "IsZGroup.of_squarefree") for the remark.
