# A nontrivial normal subgroup of a finite p-group meets the center nontrivially

Let $p$ be a prime and let $G$ be a group of order $p^n$ with $n \ge 1$. Let $N$ be a normal subgroup of $G$ with $N \ne \{1\}$. Then $N \cap Z(G) \ne \{1\}$, where $Z(G)$ is the center of $G$.

## Depends on

- [Normal subgroup](../../group-basics/normal-subgroup.md)
- [Center of a group](../../group-basics/group-center.md)

## Proof depends on

- [Conjugacy class](../../characters-of-finite-groups/burnside-s-p-a-q-b-theorem/conj-class.md), for the partition of $N$ into conjugacy classes of $G$
- [Class size times centralizer order](../../characters-of-finite-groups/burnside-s-p-a-q-b-theorem/conj-class-card-mul-centralizer-card.md), so that each class of $G$ outside $Z(G)$ has size a positive power of $p$
- [Lagrange's theorem: the order of a group is the number of cosets of a subgroup times its order](../../group-basics/lagrange-theorem.md), so that $|N|$ is a positive power of $p$

## Remarks

Mathlib states the corresponding result for every nilpotent group, finite or not, as [`Group.IsNilpotent.inf_center_ne_bot_of_normal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Nilpotent.lean#L874 "Group.IsNilpotent.inf_center_ne_bot_of_normal"); with [A finite p-group is nilpotent](a-finite-p-group-is-nilpotent.md) it gives the statement above.

## Sources

- Keith Conrad, *Conjugation in a group*, expository notes, <https://kconrad.math.uconn.edu/blurbs/grouptheory/conjclass.pdf> (copy read 10 December 2026), Theorem 6.9, p. 13.
