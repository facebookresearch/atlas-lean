# Distances between integers

For integers $m$ and $n$, their metric distance is the absolute value of the difference of their images in the reals: $d(m,n)=|(m:\mathbb R)-(n:\mathbb R)|$.

## Idea

Distinct integers are at least one unit apart. The open ball of radius $1$ about any integer therefore contains only that integer, so the metric gives the discrete topology.

## Statements

- [Integer distance as a real absolute difference (`Int.dist_eq`)](integer-distance-as-a-real-absolute-difference.md)

## In Mathlib

- [The distance formula restricted to natural numbers](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Instances/Nat.lean#L30 "Nat.dist_eq")
- [The distance formula restricted to strictly positive natural numbers](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Instances/PNat.lean#L29 "PNat.dist_eq")
- [Distinct integers are at distance at least one](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Instances/Int.lean#L42 "Int.pairwise_one_le_dist")
