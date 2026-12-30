/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Geometry.Euclidean.MongePoint
public import Mathlib.Geometry.Euclidean.Simplex
import Mathlib.Geometry.Euclidean.Angle.Incenter
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.Triangle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The orthic triangle of an acute triangle

For an acute triangle, the feet of its three altitudes form a triangle whose incenter is the
original orthocenter, so the orthocenter lies inside that triangle and bisects its angles.
We use affine coordinates on the sides to describe the feet and compare their incenter weights
with the affine coordinates of the orthocenter.

## References

* K. S. Kedlaya, *Geometry Unbound*, January 2006, §7.3, Fact 7.3.2, p. 59.
-/

open EuclideanGeometry InnerProductGeometry
open scoped RealInnerProductSpace

namespace Affine.Triangle

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

private noncomputable def vertexDot (A B C : P) : ℝ := ⟪(B -ᵥ A : V), (C -ᵥ A : V)⟫

private theorem vertexDot_comm (A B C : P) : vertexDot A B C = vertexDot A C B :=
  real_inner_comm _ _

private theorem vertexDot_pos {A B C : P} (h : ∠ B A C < Real.pi / 2) :
    0 < vertexDot A B C := by
  change 0 < ⟪(B -ᵥ A : V), (C -ᵥ A : V)⟫
  rw [← not_le, inner_nonpos_iff_pi_div_two_le_angle]
  exact not_le_of_gt h

private theorem vertexDot_add (A B C : P) :
    vertexDot B C A + vertexDot C A B = ‖(C -ᵥ B : V)‖ ^ 2 := by
  unfold vertexDot
  rw [real_inner_comm (B -ᵥ C : V), ← neg_vsub_eq_vsub_rev C B, inner_neg_left,
    ← sub_eq_add_neg, ← inner_sub_right, vsub_sub_vsub_cancel_left,
    real_inner_self_eq_norm_sq]

private theorem altitudeFoot_lineMap (t : Affine.Triangle ℝ P) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    t.altitudeFoot i = AffineMap.lineMap (t.points j) (t.points k)
      (vertexDot (t.points j) (t.points k) (t.points i) /
        ‖(t.points k -ᵥ t.points j : V)‖ ^ 2) := by
  let A := t.points i
  let B := t.points j
  let C := t.points k
  let D := t.altitudeFoot i
  have hs : ({i}ᶜ : Set (Fin 3)) = {j, k} := by
    ext l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp_all
  have hd := t.altitudeFoot_mem_affineSpan_image_compl i
  rw [hs, Set.image_pair] at hd
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hd
  have hperp : ⟪(C -ᵥ B : V), (A -ᵥ D : V)⟫ = 0 := by
    rw [← vsub_sub_vsub_cancel_right C B D, inner_sub_left]
    change ⟪(t.points k -ᵥ _ : V), (t.points i -ᵥ _ : V)⟫ -
      ⟪(t.points j -ᵥ _ : V), (t.points i -ᵥ _ : V)⟫ = 0
    rw [t.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero hik,
      t.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero hij, sub_zero]
  change D = AffineMap.lineMap B C (vertexDot B C A / ‖(C -ᵥ B : V)‖ ^ 2)
  have hr' : AffineMap.lineMap B C r = D := hr
  have hab : (A -ᵥ D : V) = (A -ᵥ B : V) - r • (C -ᵥ B : V) := by
    rw [← hr', ← vsub_sub_vsub_cancel_right A (AffineMap.lineMap B C r) B,
      AffineMap.lineMap_vsub_left]
  rw [hab, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hperp
  have hnorm : ‖(C -ᵥ B : V)‖ ^ 2 ≠ 0 := by
    apply pow_ne_zero
    rw [norm_ne_zero_iff, vsub_ne_zero]
    exact t.independent.injective.ne hjk.symm
  have he : r = vertexDot B C A / ‖(C -ᵥ B : V)‖ ^ 2 := by
    apply (eq_div_iff hnorm).mpr
    exact (sub_eq_zero.mp hperp).symm
  rw [← he, hr']

private theorem altitude_parameter_mem {A B C : P}
    (hB : 0 < vertexDot B C A) (hC : 0 < vertexDot C A B) :
    vertexDot B C A / ‖(C -ᵥ B : V)‖ ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := by
  have hsum := vertexDot_add A B C
  have hd : 0 < ‖(C -ᵥ B : V)‖ ^ 2 := hsum ▸ add_pos hB hC
  exact ⟨div_pos hB hd, (div_lt_one hd).2 (by linarith)⟩

private theorem norm_inv_sq_smul_sub (x y : V) (hx : x ≠ 0) (hy : y ≠ 0)
    (d : ℝ) (hd : 0 ≤ d) :
    ‖(d / ‖y‖ ^ 2) • y - (d / ‖x‖ ^ 2) • x‖ =
      (d / (‖x‖ * ‖y‖)) * ‖y - x‖ := by
  have hx' := norm_pos_iff.mpr hx
  have hy' := norm_pos_iff.mpr hy
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sub_sq_real, mul_pow, norm_sub_sq_real]
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hd (sq_nonneg _)), abs_of_nonneg (div_nonneg hd (sq_nonneg _)),
    real_inner_smul_left, real_inner_smul_right]
  field_simp [hx'.ne', hy'.ne']
  ring

private theorem orthic_side (t : Affine.Triangle ℝ P) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hd : 0 ≤ vertexDot (t.points i) (t.points j) (t.points k)) :
    dist (t.altitudeFoot j) (t.altitudeFoot k) =
      (vertexDot (t.points i) (t.points j) (t.points k) /
        (dist (t.points j) (t.points i) * dist (t.points k) (t.points i))) *
        dist (t.points k) (t.points j) := by
  rw [t.altitudeFoot_lineMap hij.symm hjk hik, t.altitudeFoot_lineMap hik.symm hjk.symm hij,
    vertexDot_comm (t.points i) (t.points k) (t.points j)]
  simp only [dist_eq_norm_vsub V, AffineMap.lineMap_apply, vadd_vsub_vadd_cancel_right,
    ← vsub_sub_vsub_cancel_right (t.points k) (t.points j) (t.points i)]
  exact norm_inv_sq_smul_sub _ _
    (vsub_ne_zero.mpr (t.independent.injective.ne hij.symm))
    (vsub_ne_zero.mpr (t.independent.injective.ne hik.symm)) _ hd

private theorem lineMap_vsub_base (A B O : P) (r : ℝ) :
    (AffineMap.lineMap A B r -ᵥ O : V) = (1 - r) • (A -ᵥ O : V) + r • (B -ᵥ O : V) := by
  rw [AffineMap.lineMap_apply, vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right B A O]
  module

private theorem independent_side_feet (t : Affine.Triangle ℝ P)
    (r s u : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    AffineIndependent ℝ ![AffineMap.lineMap (t.points 1) (t.points 2) r,
      AffineMap.lineMap (t.points 2) (t.points 0) s,
      AffineMap.lineMap (t.points 0) (t.points 1) u] := by
  let A := t.points 0
  let B := t.points 1
  let C := t.points 2
  rw [affineIndependent_iff_of_fintype]
  intro w hw hv i
  simp only [Fin.sum_univ_three] at hw
  let w' : Fin 3 → ℝ := ![w 1 * s + w 2 * (1 - u),
    w 2 * u + w 0 * (1 - r), w 0 * r + w 1 * (1 - s)]
  have hw' : ∑ j, w' j = 0 := by
    simp [Fin.sum_univ_three, w']
    linear_combination hw
  have hv' : Finset.univ.weightedVSub t.points w' = (0 : V) := by
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw' A,
      Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _
      (by simpa only [Fin.sum_univ_three] using hw) A,
      Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three] at hv
    have hthird : (![AffineMap.lineMap B C r, AffineMap.lineMap C A s,
        AffineMap.lineMap A B u] : Fin 3 → P) 2 = AffineMap.lineMap A B u := rfl
    change w 0 • (AffineMap.lineMap B C r -ᵥ A : V) +
        w 1 • (AffineMap.lineMap C A s -ᵥ A : V) +
        w 2 • ((![AffineMap.lineMap B C r, AffineMap.lineMap C A s,
          AffineMap.lineMap A B u] : Fin 3 → P) 2 -ᵥ A : V) = 0 at hv
    rw [hthird, lineMap_vsub_base, lineMap_vsub_base, lineMap_vsub_base] at hv
    change (w 1 * s + w 2 * (1 - u)) • (A -ᵥ A : V) +
        (w 2 * u + w 0 * (1 - r)) • (B -ᵥ A : V) +
        (w 0 * r + w 1 * (1 - s)) • (C -ᵥ A : V) = 0
    exact Eq.trans (by module) hv
  have h0 : w 1 * s + w 2 * (1 - u) = 0 :=
    (affineIndependent_iff_of_fintype ℝ t.points).mp t.independent w' hw' hv' 0
  have h1 : w 2 * u + w 0 * (1 - r) = 0 :=
    (affineIndependent_iff_of_fintype ℝ t.points).mp t.independent w' hw' hv' 1
  have h2 : w 0 * r + w 1 * (1 - s) = 0 :=
    (affineIndependent_iff_of_fintype ℝ t.points).mp t.independent w' hw' hv' 2
  have h0' : w 0 * (r * s * u + (1 - r) * (1 - s) * (1 - u)) = 0 := by
    linear_combination -(1 - s) * u * h0 + (1 - s) * (1 - u) * h1 + s * u * h2
  have hp : 0 < r * s * u + (1 - r) * (1 - s) * (1 - u) :=
    add_pos (mul_pos (mul_pos hr.1 hs.1) hu.1)
      (mul_pos (mul_pos (sub_pos.mpr hr.2) (sub_pos.mpr hs.2)) (sub_pos.mpr hu.2))
  have z0 : w 0 = 0 := (mul_eq_zero.mp h0').resolve_right hp.ne'
  have z1 : w 1 = 0 := by simpa [z0, (sub_pos.mpr hs.2).ne'] using h2
  have z2 : w 2 = 0 := by simpa [z0, hu.1.ne'] using h1
  fin_cases i <;> assumption

private theorem altitudeFoot_lineMap_dots (t : Affine.Triangle ℝ P) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    t.altitudeFoot i = AffineMap.lineMap (t.points j) (t.points k)
      (vertexDot (t.points j) (t.points k) (t.points i) /
        (vertexDot (t.points j) (t.points k) (t.points i) +
          vertexDot (t.points k) (t.points i) (t.points j))) := by
  rw [vertexDot_add, t.altitudeFoot_lineMap hij hik hjk]

private theorem altitudeFeet_independent (t : Affine.Triangle ℝ P) (ht : t.AcuteAngled) :
    AffineIndependent ℝ t.altitudeFoot := by
  let A := t.points 0
  let B := t.points 1
  let C := t.points 2
  let a := vertexDot A B C
  let b := vertexDot B C A
  let c := vertexDot C A B
  let r := b / ‖(C -ᵥ B : V)‖ ^ 2
  let s := c / ‖(A -ᵥ C : V)‖ ^ 2
  let u := a / ‖(B -ᵥ A : V)‖ ^ 2
  have ha : 0 < a := vertexDot_pos (ht 1 0 2 (by decide) (by decide) (by decide))
  have hb : 0 < b := vertexDot_pos (ht 2 1 0 (by decide) (by decide) (by decide))
  have hc : 0 < c := vertexDot_pos (ht 0 2 1 (by decide) (by decide) (by decide))
  have he : t.altitudeFoot =
      ![AffineMap.lineMap B C r, AffineMap.lineMap C A s, AffineMap.lineMap A B u] := by
    funext i
    fin_cases i
    · exact t.altitudeFoot_lineMap (by decide : (0 : Fin 3) ≠ 1) (by decide) (by decide)
    · exact t.altitudeFoot_lineMap (by decide : (1 : Fin 3) ≠ 2) (by decide) (by decide)
    · exact t.altitudeFoot_lineMap (by decide : (2 : Fin 3) ≠ 0) (by decide) (by decide)
  rw [he]
  exact t.independent_side_feet r s u (altitude_parameter_mem hb hc)
    (altitude_parameter_mem hc ha) (altitude_parameter_mem ha hb)

/-- The orthic triangle of an acute triangle has the three altitude feet as its vertices,
indexed by the original vertices. Acuteness ensures these feet are affinely independent. -/
public noncomputable def orthicTriangle (t : Affine.Triangle ℝ P) (ht : t.AcuteAngled) :
    Affine.Triangle ℝ P :=
  ⟨t.altitudeFoot, t.altitudeFeet_independent ht⟩

/-- Each vertex of the orthic triangle is the foot of the corresponding original altitude. -/
@[simp] public theorem orthicTriangle_points (t : Affine.Triangle ℝ P) (ht : t.AcuteAngled)
    (i : Fin 3) : (t.orthicTriangle ht).points i = t.altitudeFoot i := by
  simp [orthicTriangle]

private theorem orthic_side_weight (t : Affine.Triangle ℝ P) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hd : 0 ≤ vertexDot (t.points i) (t.points j) (t.points k)) :
    dist (t.altitudeFoot j) (t.altitudeFoot k) =
      (dist (t.points j) (t.points k) ^ 2 * vertexDot (t.points i) (t.points j) (t.points k)) /
        (dist (t.points j) (t.points k) * dist (t.points k) (t.points i) *
          dist (t.points i) (t.points j)) := by
  rw [t.orthic_side hij hik hjk hd, dist_comm (t.points k) (t.points j),
    dist_comm (t.points i) (t.points j)]
  field_simp [dist_ne_zero.mpr (t.independent.injective.ne hij.symm),
    dist_ne_zero.mpr (t.independent.injective.ne hik.symm),
    dist_ne_zero.mpr (t.independent.injective.ne hjk)]

private theorem incenter_unnorm_of_side (s : Affine.Triangle ℝ P) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {w L : ℝ} (hL : L ≠ 0)
    (hd : dist (s.points j) (s.points k) = w / L) :
    s.excenterWeightsUnnorm ∅ i = w / (2 * s.volume * L) := by
  have hV := s.volume_eq_height_mul hij hik hjk
  have h : 2 * s.volume * L = s.height i * w := by
    rw [hV, hd]
    field_simp [hL]
  rw [s.excenterWeightsUnnorm_empty_apply]
  field_simp [(s.height_pos i).ne', s.volume_pos.ne', hL]
  exact h

private theorem normalize_proportional {f w : Fin 3 → ℝ} {L : ℝ} (hL : L ≠ 0)
    (hw : ∑ i, w i ≠ 0) (hf : ∀ i, f i = w i / L) :
    (∑ i, f i)⁻¹ • f = fun i => w i / (∑ j, w j) := by
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, hf, ← Finset.sum_div]
  field_simp [hL, hw]

private theorem coefficient_left {a b c S : ℝ} (h : b + c ≠ 0) :
    ((b + c) * a / S) * (1 - b / (b + c)) = a * c / S := by
  rw [one_sub_div h, add_sub_cancel_left]
  by_cases hz : S = 0
  · simp [hz]
  · field_simp [h, hz]

private theorem coefficient_right {a b c S : ℝ} (h : b + c ≠ 0) :
    ((b + c) * a / S) * (b / (b + c)) = a * b / S := by
  by_cases hz : S = 0
  · simp [hz]
  · field_simp [h, hz]

private theorem orthic_weightedVSub (A B C O : P) {a b c S : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ((b + c) * a / S) •
        (AffineMap.lineMap B C (b / (b + c)) -ᵥ O : V) +
      ((c + a) * b / S) • (AffineMap.lineMap C A (c / (c + a)) -ᵥ O : V) +
      ((a + b) * c / S) • (AffineMap.lineMap A B (a / (a + b)) -ᵥ O : V) =
    ((2 * b * c) / S) • (A -ᵥ O : V) + ((2 * c * a) / S) • (B -ᵥ O : V) +
      ((2 * a * b) / S) • (C -ᵥ O : V) := by
  simp only [lineMap_vsub_base, smul_add, smul_smul, coefficient_left (add_pos hb hc).ne',
    coefficient_left (add_pos hc ha).ne', coefficient_left (add_pos ha hb).ne',
    coefficient_right (add_pos hb hc).ne', coefficient_right (add_pos hc ha).ne',
    coefficient_right (add_pos ha hb).ne']
  module

private theorem orthic_lineMap_vsub (A B C : P) {a b c S : ℝ} (h : b + c ≠ 0) :
    (AffineMap.lineMap A (AffineMap.lineMap B C (b / (b + c)))
      (2 * (((b + c) * a) / S)) -ᵥ A : V) =
      ((2 * c * a) / S) • (B -ᵥ A : V) + ((2 * a * b) / S) • (C -ᵥ A : V) := by
  rw [AffineMap.lineMap_vsub_left, lineMap_vsub_base, smul_add, smul_smul, smul_smul,
    mul_assoc, coefficient_left h, mul_assoc, coefficient_right h]
  module

/-- The orthocenter of an acute Euclidean triangle is the incenter of its orthic triangle. -/
public theorem orthocenter_eq_orthicTriangle_incenter (t : Affine.Triangle ℝ P)
    (ht : t.AcuteAngled) : t.orthocenter = (t.orthicTriangle ht).incenter := by
  let A := t.points 0
  let B := t.points 1
  let C := t.points 2
  let a := vertexDot A B C
  let b := vertexDot B C A
  let c := vertexDot C A B
  let s := t.orthicTriangle ht
  let L := dist B C * dist C A * dist A B
  let w : Fin 3 → ℝ := ![(b + c) * a, (c + a) * b, (a + b) * c]
  let S := ∑ i, w i
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have ha : 0 < a := vertexDot_pos (ht 1 0 2 (by decide) (by decide) (by decide))
  have hb : 0 < b := vertexDot_pos (ht 2 1 0 (by decide) (by decide) (by decide))
  have hc : 0 < c := vertexDot_pos (ht 0 2 1 (by decide) (by decide) (by decide))
  have hL : 0 < L := mul_pos
    (mul_pos (dist_pos.mpr (t.independent.injective.ne h12))
      (dist_pos.mpr (t.independent.injective.ne h02.symm)))
    (dist_pos.mpr (t.independent.injective.ne h01))
  have hS : 0 < S := by
    change 0 < ∑ i, w i
    simpa [Fin.sum_univ_three, w] using
      add_pos (add_pos (mul_pos (add_pos hb hc) ha) (mul_pos (add_pos hc ha) hb))
        (mul_pos (add_pos ha hb) hc)
  have hBC : dist B C ^ 2 = b + c := by
    rw [dist_eq_norm_vsub' V B C]
    exact (vertexDot_add A B C).symm
  have hCA : dist C A ^ 2 = c + a := by
    rw [dist_eq_norm_vsub' V C A]
    exact (vertexDot_add B C A).symm
  have hAB : dist A B ^ 2 = a + b := by
    rw [dist_eq_norm_vsub' V A B]
    exact (vertexDot_add C A B).symm
  have hD0 : s.points 0 = AffineMap.lineMap B C (b / (b + c)) :=
    t.altitudeFoot_lineMap_dots h01 h02 h12
  have hD1 : s.points 1 = AffineMap.lineMap C A (c / (c + a)) :=
    t.altitudeFoot_lineMap_dots h12 h01.symm h02.symm
  have hD2 : s.points 2 = AffineMap.lineMap A B (a / (a + b)) :=
    t.altitudeFoot_lineMap_dots h02.symm h12.symm h01
  have hℓ₀ : dist (s.points 1) (s.points 2) = w 0 / L := by
    change dist (t.altitudeFoot 1) (t.altitudeFoot 2) = (b + c) * a / L
    rw [← hBC]
    exact t.orthic_side_weight h01 h02 h12 ha.le
  have hℓ₁ : dist (s.points 2) (s.points 0) = w 1 / L := by
    change dist (t.altitudeFoot 2) (t.altitudeFoot 0) = (c + a) * b / L
    rw [← hCA]
    simpa only [L, mul_assoc, mul_left_comm, mul_comm] using
      t.orthic_side_weight h12 h01.symm h02.symm hb.le
  have hℓ₂ : dist (s.points 0) (s.points 1) = w 2 / L := by
    change dist (t.altitudeFoot 0) (t.altitudeFoot 1) = (a + b) * c / L
    rw [← hAB]
    simpa only [L, mul_assoc, mul_left_comm, mul_comm] using
      t.orthic_side_weight h02.symm h12.symm h01 hc.le
  have hin : s.excenterWeights ∅ = fun i => w i / S := by
    unfold Affine.Simplex.excenterWeights
    refine normalize_proportional (L := 2 * s.volume * L) (by positivity) hS.ne' ?_
    intro i
    fin_cases i
    · exact incenter_unnorm_of_side s h01 h02 h12 hL.ne' hℓ₀
    · exact incenter_unnorm_of_side s h12 h01.symm h02.symm hL.ne' hℓ₁
    · exact incenter_unnorm_of_side s h02.symm h12.symm h01 hL.ne' hℓ₂
  have hw : ∑ i, w i / S = 1 := by
    rw [← Finset.sum_div, div_self hS.ne']
  have hv (O : P) : (s.incenter -ᵥ O : V) =
      ((2 * b * c) / S) • (A -ᵥ O : V) + ((2 * c * a) / S) • (B -ᵥ O : V) +
        ((2 * a * b) / S) • (C -ᵥ O : V) := by
    rw [s.incenter_eq_affineCombination, hin,
      ← Finset.sum_smul_vsub_const_eq_affineCombination_vsub _ _ _ _ hw,
      Fin.sum_univ_three, hD0, hD1, hD2]
    exact orthic_weightedVSub A B C O ha hb hc
  have hA : s.incenter = AffineMap.lineMap A (t.altitudeFoot 0) (2 * (w 0 / S)) := by
    apply (vsub_left_injective A : Function.Injective (fun p : P => (p -ᵥ A : V)))
    change (s.incenter -ᵥ A : V) = AffineMap.lineMap A (s.points 0) (2 * (w 0 / S)) -ᵥ A
    rw [hv A, hD0, vsub_self, smul_zero, zero_add]
    exact (orthic_lineMap_vsub A B C (add_pos hb hc).ne').symm
  have hB : s.incenter = AffineMap.lineMap B (t.altitudeFoot 1) (2 * (w 1 / S)) := by
    apply (vsub_left_injective B : Function.Injective (fun p : P => (p -ᵥ B : V)))
    change (s.incenter -ᵥ B : V) = AffineMap.lineMap B (s.points 1) (2 * (w 1 / S)) -ᵥ B
    rw [hv B, hD1, vsub_self, smul_zero, add_zero]
    change ((2 * b * c) / S) • (A -ᵥ B : V) + ((2 * a * b) / S) • (C -ᵥ B : V) =
      AffineMap.lineMap B (AffineMap.lineMap C A (c / (c + a)))
        (2 * ((c + a) * b / S)) -ᵥ B
    rw [orthic_lineMap_vsub B C A (add_pos hc ha).ne']
    exact add_comm _ _
  symm
  apply t.eq_orthocenter_of_forall_mem_altitude h01
  · rw [hA, ← t.affineSpan_pair_altitudeFoot_eq_altitude 0, Set.pair_comm]
    exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨_, rfl⟩
  · rw [hB, ← t.affineSpan_pair_altitudeFoot_eq_altitude 1, Set.pair_comm]
    exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨_, rfl⟩

/-- The altitude feet of an acute triangle in any real Euclidean affine space are affinely
independent, and its orthocenter is the incenter of their triangle: it lies in that triangle's
interior and bisects each of its three unoriented vertex angles internally. The vertices and their
corresponding altitude feet are indexed by `0`, `1`, and `2`.

Johnson, Kedlaya (not read; unverified) and Wikipedia state the theorem in the Euclidean plane;
the general statement in an arbitrary real Euclidean affine space (without requiring dimension `2`)
is derived here.

Sources: Roger A. Johnson, *Modern Geometry* (1929), §253 d, p. 163,
https://archive.org/details/bwb_P9-AFM-481; Kiran S. Kedlaya, *Geometry Unbound*
(version of 17 January 2006), Fact 7.3.2, p. 59 (with acuteness implicit),
https://kskedlaya.org/geometryunbound/gu-060118.pdf; Wikipedia, *Orthocenter*,
revision 1368357951, section on the orthic triangle,
https://en.wikipedia.org/w/index.php?title=Orthocenter&oldid=1368357951. -/
public theorem exists_orthic_incenter_eq_orthocenter
    (t : Affine.Triangle ℝ P) (hacute : t.AcuteAngled) :
    ∃ hfeet : AffineIndependent ℝ t.altitudeFoot,
      let orthic : Affine.Triangle ℝ P := ⟨t.altitudeFoot, hfeet⟩
      t.orthocenter = orthic.incenter ∧
      t.orthocenter ∈ orthic.interior ∧
      ∠ (orthic.points 1) (orthic.points 0) t.orthocenter =
        ∠ t.orthocenter (orthic.points 0) (orthic.points 2) ∧
      ∠ (orthic.points 2) (orthic.points 1) t.orthocenter =
        ∠ t.orthocenter (orthic.points 1) (orthic.points 0) ∧
      ∠ (orthic.points 0) (orthic.points 2) t.orthocenter =
        ∠ t.orthocenter (orthic.points 2) (orthic.points 1) := by
  refine ⟨t.altitudeFeet_independent hacute, ?_⟩
  intro orthic
  have h : t.orthocenter = orthic.incenter := t.orthocenter_eq_orthicTriangle_incenter hacute
  rw [h]
  exact ⟨rfl, orthic.incenter_mem_interior,
    orthic.angle_incenter (by decide) (by decide) (by decide),
    orthic.angle_incenter (by decide) (by decide) (by decide),
    orthic.angle_incenter (by decide) (by decide) (by decide)⟩

end Affine.Triangle
