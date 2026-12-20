# The finite subcover test for a sequence of opens

A subset $A$ of a topological space $X$ is countably compact if and only if every sequence of open sets covering $A$ has a finite subfamily covering $A$. Here countable compactness means that every proper filter $F$ on $X$ with a countable basis and with $A\in F$ has a cluster point in $A$. A proper filter does not contain the empty set, and every neighbourhood of a cluster point meets every filter member.

## Sources

Source: Mathlib, [`isCountablyCompact_iff_countable_open_cover`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Compactness/CountablyCompact.lean#L127 "isCountablyCompact_iff_countable_open_cover").
