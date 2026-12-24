/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.SegmentIntersection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.NormNum

/-!
# The in-circle test as a lifted orientation test

For three noncollinear vertices and a query point distinct from the vertices, lifting to
$z=x^2+y^2$ sends the interior of the circumcircle to the region strictly below the plane of
the three lifted vertices. With counterclockwise vertex order the lifted determinant is
positive exactly in that interior.

## References

* David M. Mount, [*CMSC 754: Computational Geometry*][mount2020], lecture notes,
  University of Maryland, Spring 2020, Lecture 13, “Incircle Test”, pp. 80–81, and Lecture 35,
  the circumcircle lemma and “Incircle revisited”, pp. 207–209.

[mount2020]: https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf
-/

public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem lifted_det_eq (p q r s : Plane) (z : Plane → ℝ) (a b d : ℝ)
    (hp : z p = a * p 0 + b * p 1 + d) (hq : z q = a * q 0 + b * q 1 + d)
    (hr : z r = a * r 0 + b * r 1 + d) :
    let row (u : Plane) : Fin 4 → ℝ := ![u 0, u 1, z u, 1]
    (Matrix.of ![row p, row q, row r, row s]).det =
      cross (q 0 - p 0, q 1 - p 1) (r 0 - p 0, r 1 - p 1) * (a * s 0 + b * s 1 + d - z s) := by
  let row (u : Plane) : Fin 4 → ℝ := ![u 0, u 1, z u, 1]
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![row p, row q, row r, row s]
  let N : Matrix (Fin 4) (Fin 4) ℝ :=
    !![p 0, p 1, 0, 1;
       q 0, q 1, 0, 1;
       r 0, r 1, 0, 1;
       s 0, s 1, z s - (a * s 0 + b * s 1 + d), 1]
  -- Subtract the affine height from the lift column, leaving just the query's residual.
  have hN : M.updateCol 2 (fun i => ∑ j, (![ -a, -b, 1, -d] : Fin 4 → ℝ) j • M i j) = N := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, N, row, Fin.sum_univ_four, hp, hq, hr] <;> ring
  have hdet : N.det = M.det := by
    rw [← hN, Matrix.det_updateCol_sum]
    simp
  change M.det = _
  rw [← hdet, Matrix.det_succ_column N (2 : Fin 4), cross_apply]
  norm_num [N, Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  ring

/-- **The in-circle test as a lifted orientation test.** Let `t` have noncollinear vertices
$p,q,r$ in the real Euclidean plane, and let $s$ be distinct from these vertices. A lift has
height $z(u)=u_x^2+u_y^2$. There is a unique affine height $L$ with $L(u)=z(u)$ at each vertex,
so its graph is the plane through the three lifted vertices. For that height, $s$ is strictly
inside the circumcircle (its Euclidean distance to the circumcenter is less than the
circumradius) if and only if $z(s)<L(s)$. If the planar cross product $(q-p)\times(r-p)$ is
positive (counterclockwise order), this same interior condition holds if and only if the
determinant with rows $(u_x,u_y,z(u),1)$ in order $p,q,r,s$ is positive. Equality with the
plane is not counted as inside.

Mount assumes $s$ is distinct from the vertices of the triangle; the equivalence for any
$s \in \mathbb{R}^2$ (including vertices, which lie on the circumcircle and the lifted plane) is
proved here.

Source: David M. Mount, *CMSC 754: Computational Geometry*, Spring 2020, Lecture 13,
“Incircle Test”, pp. 80–81, and Lecture 35, the circumcircle lemma and “Incircle revisited”,
pp. 207–209. -/
theorem inside_circumcircle_iff_below_paraboloid_plane (t : Affine.Triangle ℝ Plane)
    (s : Plane) :
    let z (u : Plane) := u 0 ^ 2 + u 1 ^ 2
    let row (u : Plane) : Fin 4 → ℝ := ![u 0, u 1, z u, 1]
    let p := t.points 0
    let q := t.points 1
    let r := t.points 2
    (∃! L : Plane →ᵃ[ℝ] ℝ, ∀ i, L (t.points i) = z (t.points i)) ∧
    (∀ L : Plane →ᵃ[ℝ] ℝ, (∀ i, L (t.points i) = z (t.points i)) →
      (dist s t.circumcenter < t.circumradius ↔ z s < L s)) ∧
    (0 < cross (q 0 - p 0, q 1 - p 1) (r 0 - p 0, r 1 - p 1) →
      (dist s t.circumcenter < t.circumradius ↔ (0 : ℝ) <
        (Matrix.of ![row p, row q, row r, row s]).det)) := by
  dsimp only
  let c := t.circumcenter
  let R := t.circumradius
  let a := 2 * c 0
  let b := 2 * c 1
  let d := R ^ 2 - (c 0 ^ 2 + c 1 ^ 2)
  let L : Plane →ᵃ[ℝ] ℝ :=
    LinearMap.toAffineMap (a • EuclideanSpace.projₗ 0 + b • EuclideanSpace.projₗ 1) +
      AffineMap.const ℝ Plane d
  have hL (u : Plane) : L u = a * u 0 + b * u 1 + d := by simp [L]
  have hdist (u : Plane) : L u - (u 0 ^ 2 + u 1 ^ 2) = R ^ 2 - dist u c ^ 2 := by
    rw [hL, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs, a, b, d]
    ring
  have hvert (i : Fin 3) : L (t.points i) = t.points i 0 ^ 2 + t.points i 1 ^ 2 := by
    have h := hdist (t.points i)
    rw [t.dist_circumcenter_eq_circumradius i, sub_self] at h
    exact sub_eq_zero.mp h
  have hspan : affineSpan ℝ (Set.range t.points) = ⊤ :=
    t.affineSpan_eq_top finrank_euclideanSpace_fin
  have hunique (L' : Plane →ᵃ[ℝ] ℝ)
      (h : ∀ i, L' (t.points i) = t.points i 0 ^ 2 + t.points i 1 ^ 2) : L' = L := by
    apply AffineMap.ext_on hspan
    rintro _ ⟨i, rfl⟩
    rw [h i, hvert i]
  have hbelow : dist s c < R ↔ s 0 ^ 2 + s 1 ^ 2 < L s := by
    rw [← sq_lt_sq₀ dist_nonneg t.circumradius_nonneg, ← sub_pos, ← hdist, sub_pos]
  refine ⟨⟨L, hvert, hunique⟩, fun L' h => by rw [hunique L' h]; exact hbelow, ?_⟩
  intro hccw
  have hpoly (i : Fin 3) := (hvert i).symm.trans (hL (t.points i))
  have hdet := lifted_det_eq (t.points 0) (t.points 1) (t.points 2) s
    (fun u => u 0 ^ 2 + u 1 ^ 2) a b d (hpoly 0) (hpoly 1) (hpoly 2)
  dsimp only at hdet
  rw [hbelow, hdet, mul_pos_iff_of_pos_left hccw, ← hL, sub_pos]

end Cslib.Algorithms.Lean.Geometry
