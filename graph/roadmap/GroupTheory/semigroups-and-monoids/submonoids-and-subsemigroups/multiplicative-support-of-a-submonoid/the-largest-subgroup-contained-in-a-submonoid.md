# The largest subgroup contained in a submonoid

Let $G$ be a group. Forgetting inverses sends a subgroup of $G$ to its underlying submonoid, and taking support sends a submonoid to the subgroup of its elements whose inverses it contains. These maps form a Galois connection for inclusion: for every subgroup $H$ and submonoid $S$ of $G$, the underlying submonoid of $H$ is contained in $S$ if and only if $H$ is contained in the support of $S$.

Source: [Mathlib, `Subgroup.gc_toSubmonoid_mulSupport`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Submonoid/Support.lean#L60 "Subgroup.gc_toSubmonoid_mulSupport").
