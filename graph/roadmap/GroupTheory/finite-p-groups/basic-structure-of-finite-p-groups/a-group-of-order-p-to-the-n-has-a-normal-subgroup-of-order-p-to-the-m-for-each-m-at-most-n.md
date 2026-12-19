# A group of order pⁿ has a normal subgroup of order pᵐ for each m ≤ n

Let $p$ be a prime, let $n \ge 0$ be an integer and let $G$ be a group of order $p^n$. Then for every integer $m$ with $0 \le m \le n$, the group $G$ has a [normal subgroup](../../group-basics/normal-subgroup.md) of order $p^m$.

## Remarks

Mathlib states, for every finite nilpotent group $G$ and every divisor $d$ of $|G|$, that $G$ has a normal subgroup of order $d$: [`Group.IsNilpotent.exists_normal_card_eq_of_dvd_card`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Nilpotent.lean#L1157 "Group.IsNilpotent.exists_normal_card_eq_of_dvd_card").

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Corollary 4.17, p. 63.
- Keith Conrad, *Conjugation in a group*, expository notes, <https://kconrad.math.uconn.edu/blurbs/grouptheory/conjclass.pdf> (copy read 10 December 2026), Corollary 6.13, p. 15, for $n \ge 1$.
