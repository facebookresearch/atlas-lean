# Distances between integers

For any integers $m,n$ the metric distance equals $|(m:\mathbb R)-(n:\mathbb R)|$, where the notation denotes their real images.

## Idea

The signs of the integers matter for subtraction, but not for the resulting length. Restricting the same formula gives distances on the natural and positive natural numbers.

## Statements

- [Integer distance as a real absolute difference (`Int.dist_eq`)](integer-distance-as-a-real-absolute-difference.md)

## In Mathlib

- [The distance formula restricted to natural numbers](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Instances/Nat.lean#L30 "Nat.dist_eq")
- [The distance formula restricted to strictly positive natural numbers](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Instances/PNat.lean#L29 "PNat.dist_eq")
