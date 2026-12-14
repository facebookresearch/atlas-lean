# A nontrivial normal subgroup of a finite p-group meets the center nontrivially

Let $p$ be a prime and let $G$ be a group of order $p^n$ with $n \ge 1$. Let $N$ be a [normal subgroup](../../group-basics/normal-subgroup.md) of $G$ with $N \ne \{1\}$. Then $N \cap Z(G) \ne \{1\}$, where $Z(G)$ is the [center](../../group-basics/group-center.md) of $G$.

## Remarks

Mathlib states the corresponding result for every nilpotent group, finite or not, as [`Group.IsNilpotent.inf_center_ne_bot_of_normal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Nilpotent.lean#L874 "Group.IsNilpotent.inf_center_ne_bot_of_normal").

## Sources

- Keith Conrad, *Conjugation in a group*, expository notes, <https://kconrad.math.uconn.edu/blurbs/grouptheory/conjclass.pdf> (copy read 10 December 2026), Theorem 6.9, p. 13.
