# Right Kan extensions from the points are sheaves

Let $X$ be a preordered set carrying the upper-set topology, whose open sets are the upward closed subsets, and let $\mathcal C$ be a category with all limits. Regard $X$ as a category and send each point $x$ to the open set $\{y : x\le y\}$. If $P$ is a $\mathcal C$-valued presheaf on the open sets of $X$ that is a right Kan extension of a functor $F:X\to\mathcal C$ along this assignment, then $P$ is a sheaf. Here the open sets of $X$, ordered by inclusion, carry the Grothendieck topology in which a family of open subsets of $U$ covers $U$ when every point of $U$ lies in one of them.

## Sources

Source: Mathlib, [`Topology.IsUpperSet.isSheaf_of_isRightKanExtension`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Sheaves/Alexandrov.lean#L186 "Topology.IsUpperSet.isSheaf_of_isRightKanExtension").
