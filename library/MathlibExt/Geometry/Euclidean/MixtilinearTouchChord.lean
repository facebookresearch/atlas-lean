/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Between
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Geometry.Euclidean.Sphere.Tangent
import MathlibExt.Geometry.Euclidean.IncircleTangentLengths
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Geometry.Euclidean.Angle.Sphere
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Midpoint of a mixtilinear incircle's touch chord

When a circle touches the sides through a vertex and is internally tangent to the circumcircle,
the midpoint of the two side touchpoints is the triangle's incenter. The proof compares the
coefficients of the two centers along the sum of the unit vectors pointing along the sides.

## References

* Y. Zhao, *Lemmas in Euclidean Geometry*, IMO Training 2007, item 5, p. 5, states the midpoint
  theorem. The proof here uses inner products and the extended sine rule instead of Pascal's
  theorem.
-/

open EuclideanGeometry
open scoped Affine RealInnerProductSpace

namespace Affine.Triangle

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

private noncomputable def unitEdge (A B : P) : V := ‖(B -ᵥ A : V)‖⁻¹ • (B -ᵥ A : V)

private theorem norm_unitEdge {A B : P} (h : A ≠ B) : ‖(unitEdge A B : V)‖ = 1 := by
  have hn : 0 < ‖(B -ᵥ A : V)‖ := norm_pos_iff.mpr (vsub_ne_zero.mpr h.symm)
  rw [unitEdge, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']

private theorem edge_eq_dist_smul_unit {A B : P} (h : A ≠ B) :
    (B -ᵥ A : V) = dist A B • (unitEdge A B : V) := by
  have hn : ‖(B -ᵥ A : V)‖ ≠ 0 := norm_ne_zero_iff.mpr (vsub_ne_zero.mpr h.symm)
  rw [unitEdge, dist_eq_norm_vsub' V, smul_smul, mul_inv_cancel₀ hn, one_smul]

private theorem inner_unitEdge_eq_cos {A B C : P} (hAB : A ≠ B) (hAC : A ≠ C) :
    ⟪(unitEdge A B : V), (unitEdge A C : V)⟫ = Real.cos (∠ B A C) := by
  have hB : ‖(B -ᵥ A : V)‖ ≠ 0 := norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hAB.symm)
  have hC : ‖(C -ᵥ A : V)‖ ≠ 0 := norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hAC.symm)
  rw [unitEdge, unitEdge, real_inner_smul_left, real_inner_smul_right]
  change ‖(B -ᵥ A : V)‖⁻¹ * (‖(C -ᵥ A : V)‖⁻¹ *
    ⟪(B -ᵥ A : V), (C -ᵥ A : V)⟫) =
      Real.cos (InnerProductGeometry.angle (B -ᵥ A : V) (C -ᵥ A : V))
  rw [InnerProductGeometry.cos_angle]
  field_simp [hB, hC]

private theorem tangent_ray_coordinates (A B X : P) (s : Sphere P) (hAB : A ≠ B)
    (hseg : Wbtw ℝ A X B) (ht : s.IsTangentAt X line[ℝ, A, B]) :
    (X -ᵥ A : V) = dist A X • (unitEdge A B : V) ∧
    ⟪(s.center -ᵥ A : V), (unitEdge A B : V)⟫ = dist A X := by
  have hX : (X -ᵥ A : V) = dist A X • (unitEdge A B : V) := by
    obtain ⟨r, hr, he⟩ := hseg
    rw [← he, AffineMap.lineMap_vsub_left, dist_left_lineMap, Real.norm_eq_abs,
      abs_of_nonneg hr.1, ← smul_smul, ← edge_eq_dist_smul_unit hAB]
  refine ⟨hX, ?_⟩
  have ha := ht.inner_left_eq_zero_of_mem (left_mem_affineSpan_pair ℝ A B)
  have hb := ht.inner_left_eq_zero_of_mem (right_mem_affineSpan_pair ℝ A B)
  have hperp : ⟪(B -ᵥ A : V), (s.center -ᵥ X : V)⟫ = 0 := by
    simp only [← vsub_sub_vsub_cancel_right B A X, ← neg_vsub_eq_vsub_rev X s.center,
      inner_neg_right, inner_sub_left, ha, hb, sub_self, neg_zero]
  have hnorm : ⟪(unitEdge A B : V), (unitEdge A B : V)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_unitEdge hAB, one_pow]
  have h₀ : ⟪(s.center -ᵥ X : V), (unitEdge A B : V)⟫ = 0 := by
    rw [unitEdge, real_inner_smul_right, real_inner_comm (B -ᵥ A : V), hperp, mul_zero]
  rw [← vsub_add_vsub_cancel s.center X A, inner_add_left, hX, real_inner_smul_left, h₀, hnorm,
    zero_add, mul_one]

private theorem center_coordinates (t : Triangle ℝ P) (s : Sphere P) (X Y : P)
    (hspan : s.center ∈ affineSpan ℝ (Set.range t.points))
    (hXseg : Wbtw ℝ (t.points 0) X (t.points 1))
    (hYseg : Wbtw ℝ (t.points 0) Y (t.points 2))
    (hX : s.IsTangentAt X line[ℝ, t.points 0, t.points 1])
    (hY : s.IsTangentAt Y line[ℝ, t.points 0, t.points 2])
    (hd : ⟪(unitEdge (t.points 0) (t.points 1) : V),
      (unitEdge (t.points 0) (t.points 2) : V)⟫ ≠ 1) :
    let A := t.points 0
    let u : V := unitEdge A (t.points 1)
    let v : V := unitEdge A (t.points 2)
    ∃ l : ℝ, (s.center -ᵥ A : V) = l • (u + v) ∧
      l * (1 + ⟪u, v⟫) = dist A X ∧ (X -ᵥ A : V) = dist A X • u ∧
        (Y -ᵥ A : V) = dist A X • v := by
  dsimp only
  let A := t.points 0
  let B := t.points 1
  let C := t.points 2
  let u : V := unitEdge A B
  let v : V := unitEdge A C
  let d := ⟪u, v⟫
  have hAB : A ≠ B := t.independent.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have hAC : A ≠ C := t.independent.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  obtain ⟨hXv, hXu⟩ := tangent_ray_coordinates A B X s hAB hXseg hX
  obtain ⟨hYv, hYw⟩ := tangent_ray_coordinates A C Y s hAC hYseg hY
  have he := hX.dist_eq_of_mem_of_mem hY (left_mem_affineSpan_pair ℝ A B)
    (left_mem_affineSpan_pair ℝ A C)
  rw [← he] at hYv hYw
  obtain ⟨w, hw, hsum⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hspan
  have hlin : (s.center -ᵥ A : V) = (w 1 * dist A B) • u + (w 2 * dist A C) • v := by
    rw [hsum, ← Finset.sum_smul_vsub_const_eq_affineCombination_vsub _ _ _ _ hw,
      Fin.sum_univ_three]
    change w 0 • (A -ᵥ A : V) + w 1 • (B -ᵥ A : V) + w 2 • (C -ᵥ A : V) = _
    rw [vsub_self, smul_zero, zero_add, edge_eq_dist_smul_unit hAB, edge_eq_dist_smul_unit hAC,
      smul_smul, smul_smul]
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_unitEdge hAB, one_pow]
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_unitEdge hAC, one_pow]
  have hvu : ⟪v, u⟫ = d := real_inner_comm _ _
  let l := w 1 * dist A B
  let k := w 2 * dist A C
  have h₁ : l + k * d = dist A X := by
    change ⟪(s.center -ᵥ A : V), u⟫ = dist A X at hXu
    simpa only [hlin, inner_add_left, real_inner_smul_left, huu, hvu, mul_one] using hXu
  have h₂ : l * d + k = dist A X := by
    change ⟪(s.center -ᵥ A : V), v⟫ = dist A X at hYw
    simpa only [hlin, inner_add_left, real_inner_smul_left, hvv, mul_one] using hYw
  have hEq : l = k := by
    have h : (l - k) * (1 - d) = 0 := by linear_combination h₁ - h₂
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr (Ne.symm hd)))
  refine ⟨l, ?_, ?_, hXv, hYv⟩
  · rw [hlin, smul_add]
    exact congrArg (fun c : ℝ => l • u + c • v) hEq.symm
  · rw [← hEq] at h₁
    linear_combination h₁

private theorem circumcenter_inner_unitEdge (t : Triangle ℝ P) {i j : Fin 3} (hij : i ≠ j) :
    ⟪(t.circumcenter -ᵥ t.points i : V), (unitEdge (t.points i) (t.points j) : V)⟫ =
      dist (t.points i) (t.points j) / 2 := by
  let A := t.points i
  let B := t.points j
  let O := t.circumcenter
  have hA : dist A O = t.circumradius := t.dist_circumcenter_eq_circumradius i
  have hB : dist B O = t.circumradius := t.dist_circumcenter_eq_circumradius j
  rw [dist_eq_norm_vsub' V] at hA hB
  rw [← vsub_sub_vsub_cancel_right O B A] at hB
  have h₂ := congrArg (fun x : ℝ => x ^ 2) (hB.trans hA.symm)
  rw [norm_sub_sq_real] at h₂
  have h : ⟪(O -ᵥ A : V), (B -ᵥ A : V)⟫ = ‖(B -ᵥ A : V)‖ ^ 2 / 2 := by linarith
  have hn : ‖(B -ᵥ A : V)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (vsub_ne_zero.mpr (t.independent.injective.ne hij.symm))
  change ⟪(O -ᵥ A : V), (unitEdge A B : V)⟫ = dist A B / 2
  rw [unitEdge, real_inner_smul_right, h, dist_eq_norm_vsub' V]
  field_simp [hn]

/-- For pairwise distinct indices `i`, `j`, `k` of a triangle, the incircle is tangent to the
line through vertices `i` and `j` at the touchpoint opposite vertex `k`. -/
private theorem isTangentAt_insphere_touchpoint_line (t : Triangle ℝ P) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    t.insphere.IsTangentAt (t.touchpoint ∅ k) line[ℝ, t.points i, t.points j] := by
  have hcs : ({k}ᶜ : Set (Fin 3)) = {i, j} := by grind
  simpa only [Simplex.range_faceOpposite_points, hcs, Set.image_pair] using
    t.isTangentAt_insphere_touchpoint k

/-- **Mixtilinear touch-chord midpoint.** Let `t` be a nondegenerate Euclidean triangle. A
circle in its plane is internally tangent to the circumcircle and touches the sides `01` and
`02` at `X` and `Y` on the closed sides. If `X` is not vertex `0`, then the midpoint of `XY`
is the incenter. Equal tangent lengths also imply that `Y` is not vertex `0`.

The plane condition is stated as membership of the circle's center in the triangle's affine
span, so the ambient Euclidean affine space need not itself be two-dimensional. -/
public theorem incenter_eq_midpoint_mixtilinear_touchpoints (t : Triangle ℝ P)
    (ω : Sphere P) (X Y : P) (hspan : ω.center ∈ affineSpan ℝ (Set.range t.points))
    (hXseg : Wbtw ℝ (t.points 0) X (t.points 1)) (hYseg : Wbtw ℝ (t.points 0) Y (t.points 2))
    (hX : ω.IsTangentAt X line[ℝ, t.points 0, t.points 1])
    (hY : ω.IsTangentAt Y line[ℝ, t.points 0, t.points 2])
    (hXA : X ≠ t.points 0) (hω : ω.IsIntTangent t.circumsphere) :
    t.incenter = midpoint ℝ X Y := by
  let A := t.points 0
  let B := t.points 1
  let C := t.points 2
  let O := t.circumcenter
  let R := t.circumradius
  let u : V := unitEdge A B
  let v : V := unitEdge A C
  let d := ⟪u, v⟫
  let θ := ∠ B A C
  let a := dist B C
  let b := dist A C
  let c := dist A B
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hab : A ≠ B := t.independent.injective.ne h01
  have hac : A ≠ C := t.independent.injective.ne h02
  have hc : ¬ Collinear ℝ ({B, A, C} : Set P) :=
    (affineIndependent_iff_not_collinear_of_ne h01.symm h12 h02).mp t.independent
  have hθ0 : 0 < θ := angle_pos_of_not_collinear hc
  have hθπ : θ < Real.pi := angle_lt_pi_of_not_collinear hc
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hdcos : d = Real.cos θ := inner_unitEdge_eq_cos hab hac
  have hdlt : d < 1 := by
    rw [hdcos, ← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθπ.le hθ0
  have hdpos : 0 < 1 + d := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi hθ0.le (le_refl Real.pi) hθπ
    rw [Real.cos_pi, ← hdcos] at h
    linarith
  obtain ⟨l, hJ, hXcoeff, hXv, hYv⟩ := center_coordinates t ω X Y hspan hXseg hYseg hX hY hdlt.ne
  change (ω.center -ᵥ A : V) = l • (u + v) at hJ
  change l * (1 + d) = dist A X at hXcoeff
  change (X -ᵥ A : V) = dist A X • u at hXv
  change (Y -ᵥ A : V) = dist A X • v at hYv
  have hl : 0 < l := by
    by_contra! h
    have hpos : 0 < dist A X := dist_pos.mpr hXA.symm
    exact hpos.not_ge (hXcoeff ▸ mul_nonpos_of_nonpos_of_nonneg h hdpos.le)
  have hnorm : ‖u + v‖ ^ 2 = 2 * (1 + d) := by
    rw [norm_add_sq_real, norm_unitEdge hab, norm_unitEdge hac]
    change (1 : ℝ) ^ 2 + 2 * d + 1 ^ 2 = _
    ring
  have hdistJ : dist A ω.center ^ 2 = l ^ 2 * (2 * (1 + d)) := by
    rw [dist_eq_norm_vsub' V, hJ, norm_smul, Real.norm_eq_abs, abs_of_pos hl, mul_pow, hnorm]
  have hsin_sq : Real.sin θ ^ 2 = 1 - d ^ 2 := by rw [Real.sin_sq, ← hdcos]
  have hρ : ω.radius = l * Real.sin θ := by
    apply (sq_eq_sq₀ (ω.radius_nonneg_of_mem hX.mem_sphere) (mul_nonneg hl.le hsin.le)).mp
    have h := hX.dist_sq_eq_of_mem (left_mem_affineSpan_pair ℝ A B)
    rw [hdistJ, ← hXcoeff] at h
    rw [mul_pow, hsin_sq]
    linear_combination -h
  have hdot : ⟪u + v, (O -ᵥ A : V)⟫ = (c + b) / 2 := by
    rw [real_inner_comm (O -ᵥ A : V), inner_add_right]
    change ⟪(O -ᵥ A : V), unitEdge A B⟫ + ⟪(O -ᵥ A : V), unitEdge A C⟫ = _
    rw [circumcenter_inner_unitEdge t h01, circumcenter_inner_unitEdge t h02]
    change c / 2 + b / 2 = (c + b) / 2
    ring
  have hO : ‖(O -ᵥ A : V)‖ = R := by
    rw [← dist_eq_norm_vsub' V]
    exact t.dist_circumcenter_eq_circumradius 0
  have hA : a = 2 * R * Real.sin θ :=
    (div_eq_iff hsin.ne').mp (t.dist_div_sin_angle_eq_two_mul_circumradius h01.symm h12 h02)
  have htangent : dist ω.center O = R - ω.radius := by
    simpa only [Simplex.circumsphere_center, Simplex.circumsphere_radius] using hω.dist_center
  have hsquare := congrArg (fun x : ℝ => x ^ 2) htangent
  rw [dist_eq_norm_vsub V, ← vsub_sub_vsub_cancel_right ω.center O A, hJ, norm_sub_sq_real,
    norm_smul, Real.norm_eq_abs, abs_of_pos hl, mul_pow, hnorm, hO, real_inner_smul_left,
    hdot, hρ] at hsquare
  have hcoef : l * (1 + d) ^ 2 = c + b - a := by
    have h : l * (l * (1 + d) ^ 2 - (c + b - a)) = 0 := by
      linear_combination hsquare + l ^ 2 * hsin_sq + l * hA
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hl.ne')
  let X₀ := t.touchpoint ∅ 2
  let Y₀ := t.touchpoint ∅ 1
  have hX₀ := isTangentAt_insphere_touchpoint_line t h01 h02 h12
  have hY₀ := isTangentAt_insphere_touchpoint_line t h02 h01 h12.symm
  have hIspan : t.insphere.center ∈ affineSpan ℝ (Set.range t.points) := by
    simpa only [Simplex.insphere_center] using t.incenter_mem_affineSpan_range
  obtain ⟨k, hI, hIcoeff, -, -⟩ := center_coordinates t t.insphere X₀ Y₀ hIspan
    (t.sbtw_touchpoint_empty h02 h01 h12.symm).wbtw
    (t.sbtw_touchpoint_empty h01 h02 h12).wbtw hX₀ hY₀ hdlt.ne
  change (t.incenter -ᵥ A : V) = k • (u + v) at hI
  change k * (1 + d) = dist A X₀ at hIcoeff
  have hlen : dist A X₀ = (c + b - a) / 2 := by
    have h := t.dist_touchpoint_eq_semiperimeter_sub 0 2 h02
    rw [Fin.sum_univ_three] at h
    change dist A X₀ = (a + dist C A + c) / 2 - a at h
    rw [dist_comm C A] at h
    change dist A X₀ = (a + b + c) / 2 - a at h
    linarith
  rw [hlen] at hIcoeff
  have hMidCoeff : k = dist A X / 2 := by
    have h : (k - dist A X / 2) * (1 + d) = 0 := by
      rw [← hXcoeff]
      linear_combination hIcoeff - hcoef / 2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hdpos.ne')
  apply (vsub_left_injective A : Function.Injective (fun p : P => (p -ᵥ A : V)))
  change (t.incenter -ᵥ A : V) = (midpoint ℝ X Y -ᵥ A : V)
  rw [hI, hMidCoeff, ← vsub_add_vsub_cancel (midpoint ℝ X Y) X A, midpoint_vsub_left,
    ← vsub_sub_vsub_cancel_right Y X A, hXv, hYv]
  rw [invOf_eq_inv]
  module

end Affine.Triangle
