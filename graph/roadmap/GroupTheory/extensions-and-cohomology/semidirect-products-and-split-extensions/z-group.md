# Z-group: a group whose Sylow subgroups are all cyclic

A group $G$ is a *Z-group* if, for every prime $p$, every [Sylow $p$-subgroup](../../sylow-and-hall-subgroups/sylow-theorems/sylow-subgroup.md) of $G$ is cyclic. Here a Sylow $p$-subgroup is a maximal $p$-subgroup: a subgroup $P$ such that every $g \in P$ satisfies $g^{p^k} = 1$ for some nonnegative integer $k$, and that is contained in no larger subgroup with this property. The definition makes no finiteness assumption.

## Sources

- K. Conrad, *Semidirect products*, expository note, <https://kconrad.math.uconn.edu/blurbs/grouptheory/semidirect-product.pdf> (version dated 25 April 2026), Remark 10.3, p. 23, for finite groups all of whose Sylow subgroups are cyclic.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`IsZGroup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/ZGroup.lean#L39 "IsZGroup"), in `Mathlib.GroupTheory.SpecificGroups.ZGroup`.
