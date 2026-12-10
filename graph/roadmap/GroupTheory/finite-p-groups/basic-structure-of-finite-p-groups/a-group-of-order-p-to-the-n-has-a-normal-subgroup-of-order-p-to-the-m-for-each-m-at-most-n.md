# A group of order pⁿ has a normal subgroup of order pᵐ for each m ≤ n

Let $p$ be a prime, let $n \ge 0$ be an integer and let $G$ be a group of order $p^n$. Then for every integer $m$ with $0 \le m \le n$, the group $G$ has a normal subgroup of order $p^m$.

## Depends on

- [Normal subgroup](../../group-basics/normal-subgroup.md)

## Proof depends on

- [A nontrivial finite p-group has nontrivial center](a-nontrivial-finite-p-group-has-nontrivial-center.md), for a central element of order $p$ when $n \ge 1$
- [Order of an element of a group](../../orders-and-spectra/element-orders/order-of-an-element.md), to pass from a nontrivial central element to one of order $p$
- [Quotient group by a normal subgroup](../../group-basics/quotient-group.md), for the induction on $n$ through $G/N$ with $N$ central of order $p$
- [Correspondence theorem for groups](../../group-basics/homomorphisms-and-isomorphism-theorems/correspondence-theorem.md), to lift the normal subgroups of $G/N$ to $G$
- [The kernel of a homomorphism from a group is a normal subgroup](../../group-basics/homomorphisms-and-isomorphism-theorems/kernel-is-normal.md), for the normality of the lifted subgroups

## Remarks

Mathlib states, for every finite nilpotent group $G$ and every divisor $d$ of $|G|$, that $G$ has a normal subgroup of order $d$: [`Group.IsNilpotent.exists_normal_card_eq_of_dvd_card`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Nilpotent.lean#L1157 "Group.IsNilpotent.exists_normal_card_eq_of_dvd_card"). With [A finite p-group is nilpotent](a-finite-p-group-is-nilpotent.md) it gives the statement above.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Corollary 4.17, p. 63.
- Keith Conrad, *Conjugation in a group*, expository notes, <https://kconrad.math.uconn.edu/blurbs/grouptheory/conjclass.pdf> (copy read 10 December 2026), Corollary 6.13, p. 15, for $n \ge 1$.
