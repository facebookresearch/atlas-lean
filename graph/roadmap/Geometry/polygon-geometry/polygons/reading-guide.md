# Reading guide: polygons and quadrilaterals

A study progression through the quadrilateral geometry of the olympiad and classical curriculum. It links Mathlib for the results Mathlib already proves, at the pinned revision, and the pages of this chapter for the rest.

## 1. Results in Mathlib

- Ptolemy's theorem for a convex cyclic quadrilateral: [`EuclideanGeometry.mul_dist_add_mul_dist_eq_mul_dist_of_cospherical`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Sphere/Ptolemy.lean#L57 "EuclideanGeometry.mul_dist_add_mul_dist_eq_mul_dist_of_cospherical"); Ptolemy's inequality for any four points: [`EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Inversion/Basic.lean#L179 "EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist").
- Opposite angles of a cyclic quadrilateral, for oriented angles mod $\pi$ and pairwise distinct vertices, and the converse, whose conclusion is "concyclic or collinear": [`EuclideanGeometry.Cospherical.two_zsmul_oangle_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Angle/Sphere.lean#L260 "EuclideanGeometry.Cospherical.two_zsmul_oangle_eq") and [`EuclideanGeometry.concyclic_or_collinear_of_two_zsmul_oangle_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Angle/Sphere.lean#L611 "EuclideanGeometry.concyclic_or_collinear_of_two_zsmul_oangle_eq").
- Intersecting chords, the diagonals of a cyclic quadrilateral: [`EuclideanGeometry.mul_dist_eq_mul_dist_of_cospherical_of_angle_eq_pi`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Sphere/Power.lean#L119 "EuclideanGeometry.mul_dist_eq_mul_dist_of_cospherical_of_angle_eq_pi").
- The British flag theorem for a rectangle: [`EuclideanGeometry.dist_sq_add_dist_sq_eq_dist_sq_add_dist_sq_of_angle_eq_pi_div_two`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/BritishFlag.lean#L102 "EuclideanGeometry.dist_sq_add_dist_sq_eq_dist_sq_add_dist_sq_of_angle_eq_pi_div_two").

## 2. General quadrilaterals

[Varignon's theorem](varignon.md), [Euler's quadrilateral theorem](euler-quadrilateral.md), and [Bretschneider's formula](bretschneider-formula.md).

## 3. Cyclic quadrilaterals

[Brahmagupta's formula](brahmagupta-area.md), [Brahmagupta's theorem](cyclic-quadrilaterals/brahmagupta-theorem-orthodiagonal.md), the [Japanese theorem](japanese-theorem-concyclic-quadrilateral.md) and [Brocard's theorem](cyclic-quadrilaterals/brocard-theorem.md), which uses the radical axes of the [circles reading guide](../../euclidean-geometry/circles-and-conics/reading-guide.md).

## 4. Tangential and bicentric quadrilaterals

[Pitot's theorem](tangential-and-bicentric-quadrilaterals/pitot-theorem.md), [Anne's theorem](tangential-and-bicentric-quadrilaterals/anne-theorem.md), [Newton's theorem](tangential-and-bicentric-quadrilaterals/newton-theorem-tangential-quadrilateral.md) and [Fuss's theorem](tangential-and-bicentric-quadrilaterals/fuss-theorem.md), with [Poncelet's porism](../../euclidean-geometry/circles-and-conics/closure-of-poncelet-paths.md) as the general closure statement.

## 5. Complete quadrilaterals

The [Miquel point of four lines](complete-quadrilaterals/miquel-point-four-lines.md), the [Newton–Gauss line](complete-quadrilaterals/newton-gauss-line.md) and the [Gauss–Bodenmiller theorem](complete-quadrilaterals/gauss-bodenmiller-theorem.md).

## 6. Squares on sides

The [Finsler–Hadwiger theorem](square-constructions/finsler-hadwiger-theorem/README.md) and [Van Aubel's theorem](square-constructions/van-aubel-s-theorem/README.md).
