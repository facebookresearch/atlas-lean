# Connected space

A *separation* of a topological space $X$ is a pair $U, V$ of disjoint nonempty open subsets of $X$ with $U \cup V = X$. The space $X$ is *connected* if it has no separation.

## Remarks

- The empty space has no separation, so it is connected in this sense. Mathlib calls a space without a separation *preconnected* and keeps the word *connected* for nonempty spaces.

## Sources

- James R. Munkres, Topology, 2nd edition, Prentice Hall, 2000.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`PreconnectedSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Connected/Basic.lean#L697 "PreconnectedSpace") and [`ConnectedSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Connected/Basic.lean#L705 "ConnectedSpace").
