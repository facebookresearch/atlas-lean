# Triangle congruence

Match the vertices of one ordered triple with those of another, in possibly different metric spaces. If the three corresponding side lengths agree, the triples are congruent: all distances between matching pairs of vertices agree. The vertices need not be distinct.

## Idea

Match the labels before comparing the lengths: each side is compared with the side joining the same two labels in the other triple.

Source: Mathlib, [the three-side criterion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Congruence.lean#L51 "EuclideanGeometry.side_side_side").

## Statements

- [The side–side–side congruence criterion](side-side-side.md)
- [The side–angle–side congruence criterion](side-angle-side.md) — the angle lies between the two given sides.
- [The angle–side–angle congruence criterion](angle-side-angle.md) — the given side joins the two angle vertices.
- [The angle–angle–side congruence criterion](angle-angle-side.md) — the given side is opposite one of the two angles.
- [Congruent point families have matching angles](angles-of-congruent-point-families.md)

## In Mathlib

- [Characterisation of congruence by distances between indexed vertices of two triples](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Congruence.lean#L45 "EuclideanGeometry.triangle_congruent_iff_dist_eq")
