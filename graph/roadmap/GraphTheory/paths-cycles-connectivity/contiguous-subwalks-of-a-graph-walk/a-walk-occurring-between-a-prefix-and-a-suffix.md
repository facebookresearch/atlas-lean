# A walk occurring between a prefix and a suffix

Let $p$ and $q$ be walks in the same simple graph. The walk $p$ is a contiguous subwalk of $q$ if $q$ is the concatenation of a prefix, then $p$, then a suffix, with matching endpoints. Either the prefix or the suffix may have length zero, so a walk is a subwalk of itself. A length-zero walk at a vertex $v$ is a subwalk of $q$ precisely when $q$ visits $v$.

Source: Mathlib, [`SimpleGraph.Walk.IsSubwalk`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Walk/Subwalks.lean#L33 "SimpleGraph.Walk.IsSubwalk").
