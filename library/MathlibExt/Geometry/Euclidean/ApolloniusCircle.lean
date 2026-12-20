/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Geometry.Euclidean.PerpBisector
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The circle of Apollonius

The distance-ratio locus in a real inner product space is a sphere, or a perpendicular
bisector at ratio one. For distinct points and a positive ratio other than one, the two
signed division points are the ends of a diameter. The centers and radii also satisfy the
orthogonality identity with every sphere through both fixed points.

See K. S. Kedlaya, *Geometry Unbound*, Theorem 6.5.1, and R. A. Johnson, *Modern Geometry*,
§§55 and 58–60.
-/

public section

open scoped RealInnerProductSpace

namespace EuclideanGeometry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma dist_lineMap_sq (p a b : V) (t : ℝ) :
    dist p (AffineMap.lineMap a b t) ^ 2 =
      ‖p - a‖ ^ 2 - 2 * t * ⟪p - a, b - a⟫ + t ^ 2 * ‖b - a‖ ^ 2 := by
  rw [dist_eq_norm, AffineMap.lineMap_apply_module',
    show p - (t • (b - a) + a) = (p - a) - t • (b - a) by abel,
    norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private lemma dist_right_sq (p a b : V) :
    dist p b ^ 2 = ‖p - a‖ ^ 2 - 2 * ⟪p - a, b - a⟫ + ‖b - a‖ ^ 2 := by
  simpa only [AffineMap.lineMap_apply_one, mul_one, one_pow, one_mul] using
    dist_lineMap_sq p a b 1

private lemma ratio_den_ne_zero {k : ℝ} (hk : 0 < k) (hk₁ : k ≠ 1) : 1 - k ^ 2 ≠ 0 := by
  intro h
  apply hk₁
  have : (k - 1) * (k + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp this with hz | hz
  · linarith
  · linarith

private lemma ratio_coeffs {k : ℝ} (hq : 1 - k ^ 2 ≠ 0) :
    let q := 1 - k ^ 2
    let t := -k ^ 2 / q
    q * t = -k ^ 2 ∧ t ^ 2 - t = (k / |q|) ^ 2 := by
  dsimp
  constructor
  · field_simp
  · simp only [div_pow, sq_abs]
    field_simp [hq]
    ring

/-- For `k > 0` with `k ≠ 1`, the locus `{p | dist p a = k * dist p b}` is the sphere
whose center has affine parameter `-k² / (1 - k²)` on the line from `a` to `b`, and whose radius
is `k * dist a b / |1 - k²|`. -/
private lemma apollonius_locus {k : ℝ} (hk : 0 < k) (hk₁ : k ≠ 1) (a b : V) :
    {p : V | dist p a = k * dist p b} =
      Metric.sphere (AffineMap.lineMap a b (-k ^ 2 / (1 - k ^ 2)))
        (k * dist a b / |1 - k ^ 2|) := by
  let q := 1 - k ^ 2
  let t := -k ^ 2 / q
  let r := k * dist a b / |q|
  have hq : q ≠ 0 := ratio_den_ne_zero hk hk₁
  have ⟨ht, hs⟩ := ratio_coeffs hq
  change q * t = -k ^ 2 at ht
  change t ^ 2 - t = (k / |q|) ^ 2 at hs
  have hr : r ^ 2 = (k / |q|) ^ 2 * ‖b - a‖ ^ 2 := by
    dsimp only [r]
    rw [dist_comm a b, dist_eq_norm]
    ring
  ext p
  change dist p a = k * dist p b ↔ dist p (AffineMap.lineMap a b t) = r
  have hsq : dist p a ^ 2 - (k * dist p b) ^ 2 =
      q * (dist p (AffineMap.lineMap a b t) ^ 2 - r ^ 2) := by
    rw [mul_pow, dist_right_sq p a b, dist_eq_norm, dist_lineMap_sq, hr, ← hs]
    dsimp only [q] at ht ⊢
    linear_combination (2 * ⟪p - a, b - a⟫ - ‖b - a‖ ^ 2) * ht
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity
  rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg hk.le dist_nonneg),
    ← sq_eq_sq₀ dist_nonneg hr₀, ← sub_eq_zero, hsq, mul_eq_zero]
  simp [hq, sub_eq_zero]

/-- The points equidistant from `a` and `b` form their perpendicular bisector. -/
private lemma apollonius_locus_one (a b : V) :
    {p : V | dist p a = (1 : ℝ) * dist p b} = (AffineSubspace.perpBisector a b : Set V) := by
  ext p
  change dist p a = (1 : ℝ) * dist p b ↔ p ∈ AffineSubspace.perpBisector a b
  rw [one_mul, AffineSubspace.mem_perpBisector_iff_dist_eq]

/-- For `k > 0`, `k ≠ 1`, let `c` and `r` be the center and radius of the ratio-`k` sphere.
If `dist o a = dist o b`, the sphere about `o` of radius `dist o a` satisfies
`dist o c ^ 2 = dist o a ^ 2 + r ^ 2`. The two radii at each common point are orthogonal. -/
private lemma apollonius_orthogonal {k : ℝ} (hk : 0 < k) (hk₁ : k ≠ 1) {a b o : V}
    (heq : dist o a = dist o b) :
    let c := AffineMap.lineMap a b (-k ^ 2 / (1 - k ^ 2))
    let r := k * dist a b / |1 - k ^ 2|
    dist o c ^ 2 = dist o a ^ 2 + r ^ 2 ∧
      ∀ p : V, dist p c = r → dist p o = dist o a → ⟪p - c, p - o⟫ = 0 := by
  let q := 1 - k ^ 2
  let t := -k ^ 2 / q
  let c := AffineMap.lineMap a b t
  let r := k * dist a b / |q|
  change dist o c ^ 2 = dist o a ^ 2 + r ^ 2 ∧ _
  have hs : t ^ 2 - t = (k / |q|) ^ 2 := (ratio_coeffs (ratio_den_ne_zero hk hk₁)).2
  have hr : r ^ 2 = (k / |q|) ^ 2 * ‖b - a‖ ^ 2 := by
    dsimp only [r]
    rw [dist_comm a b, dist_eq_norm]
    ring
  have hi : 2 * ⟪o - a, b - a⟫ = ‖b - a‖ ^ 2 := by
    have he := congrArg (fun z : ℝ ↦ z ^ 2) heq
    rw [dist_right_sq o a b, dist_eq_norm] at he
    linarith
  have horth : dist o c ^ 2 = dist o a ^ 2 + r ^ 2 := by
    rw [show c = AffineMap.lineMap a b t by rfl, dist_lineMap_sq, hr, ← hs, dist_eq_norm]
    linear_combination -t * hi
  refine ⟨horth, fun p hp ho ↦ ?_⟩
  have e := norm_sub_sq_real (p - c) (p - o)
  rw [show (p - c) - (p - o) = o - c by abel, ← dist_eq_norm, ← dist_eq_norm,
    ← dist_eq_norm, hp, ho, horth] at e
  linarith

/-- **Circle of Apollonius.** Let `a ≠ b` be points of a real inner product space and let
`k > 0` with `k ≠ 1`. The locus `{x | dist x a = k * dist x b}` is the sphere with center
`c = (1 - k²)⁻¹ • (a - k² • b)` and positive radius `r = k * dist a b / |1 - k²|`.
The center is on the line from `a` to `b`, at affine parameter `-k² / (1 - k²)`.

Let `p` and `q` be the points on this line at parameters `u = k / (1 + k)` and
`v = k / (k - 1)`, respectively. Then `0 < u < 1` and either `v < 0` or `1 < v`, so
`p` divides the segment internally and `q` externally. Both satisfy the distance-ratio
condition, their midpoint is `c`, and `dist p q = 2 * r`, so they are the ends of a diameter.
At ratio one the locus `{x | dist x a = dist x b}` is the perpendicular bisector of `a` and `b`.

For each center `o` with `dist o a = dist o b`, the sphere through `a` and `b` with center `o`
has radius `dist o a`. It satisfies `dist o c ^ 2 = dist o a ^ 2 + r ^ 2`, and at each common
point `x` the radius vectors `x - c` and `x - o` have inner product zero. -/
lemma circle_of_apollonius {k : ℝ} (hk : 0 < k) (hk₁ : k ≠ 1) {a b : V} (hab : a ≠ b) :
    let t := -k ^ 2 / (1 - k ^ 2)
    let c := AffineMap.lineMap a b t
    let r := k * dist a b / |1 - k ^ 2|
    let u := k / (1 + k)
    let v := k / (k - 1)
    let p := AffineMap.lineMap a b u
    let q := AffineMap.lineMap a b v
    {x | dist x a = k * dist x b} = Metric.sphere c r ∧
      c = (1 - k ^ 2)⁻¹ • (a - k ^ 2 • b) ∧ 0 < r ∧
      (0 < u ∧ u < 1) ∧ (v < 0 ∨ 1 < v) ∧
      dist p a = k * dist p b ∧ dist q a = k * dist q b ∧
      midpoint ℝ p q = c ∧ dist p q = 2 * r ∧
      {x | dist x a = (1 : ℝ) * dist x b} = (AffineSubspace.perpBisector a b : Set V) ∧
      ∀ o : V, dist o a = dist o b → dist o c ^ 2 = dist o a ^ 2 + r ^ 2 ∧
        ∀ x : V, dist x c = r → dist x o = dist o a → ⟪x - c, x - o⟫ = 0 := by
  dsimp only
  let t := -k ^ 2 / (1 - k ^ 2)
  let u := k / (1 + k)
  let v := k / (k - 1)
  have hd := ratio_den_ne_zero hk hk₁
  have hu₀ : 0 < 1 + k := by linarith
  have hv₀ : k - 1 ≠ 0 := sub_ne_zero.mpr hk₁
  have hm : (u + v) / 2 = t := by
    dsimp only [u, v, t]
    field_simp [hu₀.ne', hv₀, hd]
    ring
  have hu : u = k * (1 - u) := by
    dsimp only [u]
    field_simp [hu₀.ne']
    ring
  have hv : v = k * -(1 - v) := by
    dsimp only [v]
    field_simp [hv₀]
    ring
  have huv : u - v = 2 * k / (1 - k ^ 2) := by
    dsimp only [u, v]
    field_simp [hu₀.ne', hv₀, hd]
    ring
  have hunit : 1 - t = (1 - k ^ 2)⁻¹ := by
    dsimp only [t]
    field_simp [hd]
    ring
  have hcoeff : t = -((1 - k ^ 2)⁻¹ * k ^ 2) := by
    dsimp only [t, div_eq_mul_inv]
    ring
  have center : AffineMap.lineMap a b t = (1 - k ^ 2)⁻¹ • (a - k ^ 2 • b) := by
    rw [AffineMap.lineMap_apply_module, hunit, hcoeff, smul_sub, smul_smul, neg_smul]
    exact (sub_eq_add_neg _ _).symm
  have divides (s : ℝ) (hs : |s| = k * |1 - s|) :
      dist (AffineMap.lineMap a b s) a = k * dist (AffineMap.lineMap a b s) b := by
    rw [dist_lineMap_left, dist_lineMap_right, Real.norm_eq_abs, Real.norm_eq_abs, hs, mul_assoc]
  refine ⟨apollonius_locus hk hk₁ a b, center,
    div_pos (mul_pos hk (dist_pos.mpr hab)) (abs_pos.mpr hd),
    ⟨div_pos hk hu₀, (div_lt_one hu₀).2 (by linarith)⟩, ?_, ?_, ?_, ?_, ?_,
    apollonius_locus_one a b, fun o ho ↦ apollonius_orthogonal hk hk₁ ho⟩
  · rcases lt_or_gt_of_ne hk₁ with h | h
    · exact .inl (div_neg_of_pos_of_neg hk (sub_neg.mpr h))
    · exact .inr ((lt_div_iff₀ (sub_pos.mpr h)).2 (by linarith))
  · apply divides
    calc
      |u| = |k * (1 - u)| := congrArg abs hu
      _ = k * |1 - u| := by rw [abs_mul, abs_of_pos hk]
  · apply divides
    calc
      |v| = |k * -(1 - v)| := congrArg abs hv
      _ = k * |1 - v| := by rw [abs_mul, abs_of_pos hk, abs_neg]
  · change midpoint ℝ (AffineMap.lineMap a b u) (AffineMap.lineMap a b v) =
      AffineMap.lineMap a b t
    rw [midpoint_eq_smul_add, invOf_eq_inv, ← hm]
    simp only [AffineMap.lineMap_apply_module]
    module
  · change dist (AffineMap.lineMap a b u) (AffineMap.lineMap a b v) = _
    rw [dist_lineMap_lineMap, Real.dist_eq, huv, abs_div, abs_of_pos (by positivity : 0 < 2 * k)]
    ring

end EuclideanGeometry
