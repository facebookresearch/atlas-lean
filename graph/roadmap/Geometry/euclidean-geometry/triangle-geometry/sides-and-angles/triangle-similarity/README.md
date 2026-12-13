# Triangle similarity

Take two ordered triples, each in an affine space with the metric induced by a real inner product on its translation space. If the first triple is noncollinear and the angles at its second and third vertices equal the corresponding unoriented angles of the other triple, their side lengths agree up to a single positive scale factor.

## Idea

Think of comparing lengths in two different units: the lengths need not agree, but the same positive conversion factor must work for every pair of vertices.

Source: Mathlib, [the angle–angle criterion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Similarity.lean#L36 "EuclideanGeometry.similar_of_angle_angle"), with similarity read as a common positive distance scale by [the distance criterion for similarity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Similarity.lean#L242 "similar_iff_exists_pos_dist_eq").

## Statements

- [The angle–angle similarity criterion](angle-angle.md)
- [The side–angle–side similarity criterion](side-angle-side.md)
- [Similar triples have three matching angles](matching-angles.md)

## In Mathlib

- [Similarity of indexed point families in pseudometric spaces in terms of a common positive distance scale](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Similarity.lean#L242 "similar_iff_exists_pos_dist_eq")
