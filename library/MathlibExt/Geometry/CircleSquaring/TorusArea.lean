/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.CircleSquaring.PairEnergy
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Small figures on the torus

The quotient is injective on a centered fundamental square. We compute areas there
and compare each figure with two nearby figures after small translations.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real

namespace MathlibExt.Geometry.CircleSquaring

/-- The Euclidean plane in the coordinates of the circle-squaring problem. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Reduction of the two coordinates modulo one. -/
def project : Plane →+ Torus where
  toFun x i := ↑(x i)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; exact AddCircle.coe_add _ _ _

private lemma project_continuous : Continuous project := by
  apply continuous_pi
  intro i
  exact (AddCircle.continuous_mk' (1 : ℝ)).comp (PiLp.continuous_apply 2 _ i)

/-- Projection is injective on the half-open fundamental square centered at zero,
by `AddCircle.coe_eq_coe_iff_of_mem_Ioc` in each coordinate. -/
lemma project_inj {x y : Plane} (hx : ∀ i, x i ∈ Ioc (-(1 / 2)) (-(1 / 2) + 1))
    (hy : ∀ i, y i ∈ Ioc (-(1 / 2)) (-(1 / 2) + 1)) (h : project x = project y) : x = y := by
  ext i
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc (hx i) (hy i)).mp (congrFun h i)

private lemma project_area {S : Set Plane} (hc : IsCompact S)
    (hs : ∀ x ∈ S, ∀ i, |x i| < 1 / 2) :
    volume.real (project '' S) = volume.real S := by
  let e := MeasurableEquiv.toLp 2 (Fin 2 → ℝ)
  let F := {x : Fin 2 → ℝ | ∀ i, x i ∈ Ioc (-(1 / 2)) (-(1 / 2) + 1)}
  let q := fun x : Fin 2 → ℝ => project (e x)
  have he (x) (hx : x ∈ S) (i) : x i ∈ Ioc (-(1 / 2)) (-(1 / 2) + 1) := by
    obtain ⟨hl, hu⟩ := abs_lt.mp (hs x hx i)
    exact ⟨hl, by linarith⟩
  have eq : (q ⁻¹' (project '' S)) ∩ F = e ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, h⟩, hx⟩
      change e x ∈ S
      exact (project_inj (he y hy) (y := e x) hx h) ▸ hy
    · intro hx
      exact ⟨⟨e x, hx, rfl⟩, he (e x) hx⟩
  have hm := (hc.image project_continuous).measurableSet
  have hq : Measurable q := project_continuous.measurable.comp e.measurable
  have hv : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simp [AddCircle.volume_eq_smul_haarAddCircle]
  rw [← integral_indicator_one hm]
  refine Eq.trans (b := ∫ x in F, (project '' S).indicator (1 : Torus → ℝ) (q x)) ?_ ?_
  · change (∫ x, (project '' S).indicator (1 : Torus → ℝ) x
      ∂Measure.pi (fun _ : Fin 2 => (volume : Measure UnitAddCircle))) = _
    rw [hv]
    exact UnitAddTorus.integral_preimage ((project '' S).indicator (1 : Torus → ℝ))
      (fun _ => -(1 / 2))
  have hind (x) : (project '' S).indicator (1 : Torus → ℝ) (q x) =
      (q ⁻¹' (project '' S)).indicator (1 : (Fin 2 → ℝ) → ℝ) x := by
    by_cases h : q x ∈ project '' S
    · rw [indicator_of_mem h, indicator_of_mem (show x ∈ q ⁻¹' (project '' S) from h)]
      rfl
    · rw [indicator_of_notMem h, indicator_of_notMem (show x ∉ q ⁻¹' (project '' S) from h)]
  have hp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm _
  simp_rw [hind]
  rw [integral_indicator_one (hm.preimage hq), Measure.real_def,
    Measure.restrict_apply (hm.preimage hq), eq,
    hp.measure_preimage hc.measurableSet.nullMeasurableSet]
  rfl

/-- The projected closed disc centered at zero with radius `r`, empty for `r < 0`. -/
def disc (r : ℝ) : Set Torus := project '' Metric.closedBall 0 r

/-- The projected closed square centered at zero with half-side `r`, empty for `r < 0`. -/
def square (r : ℝ) : Set Torus := project '' {x : Plane | ∀ i, |x i| ≤ r}

/-- A coordinate bound on the lifted disc from `PiLp.norm_apply_le`. -/
private lemma coords {x : Plane} {r : ℝ} (h : x ∈ Metric.closedBall (0 : Plane) r) (i) :
    |x i| ≤ r := by
  rw [Metric.mem_closedBall, dist_zero_right] at h
  simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le x i).trans h

private lemma cube_eq (r : ℝ) :
    {x : Plane | ∀ i, |x i| ≤ r} =
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' Icc (fun _ => -r) (fun _ => r) := by
  ext x
  simp only [mem_ofPred_eq, abs_le, mem_preimage, mem_Icc, Pi.le_def, forall_and]
  rfl

private lemma compact_cube (r : ℝ) : IsCompact {x : Plane | ∀ i, |x i| ≤ r} := by
  rw [cube_eq]
  exact (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).isCompact_preimage.mpr isCompact_Icc

/-- The projected closed disc is measurable for every real `r`, by `IsCompact.image`
and `IsCompact.measurableSet`. -/
lemma measurable_disc (r : ℝ) : MeasurableSet (disc r) :=
  ((isCompact_closedBall (0 : Plane) r).image project_continuous).measurableSet

/-- The projected closed square is measurable for every real `r`, by `IsCompact.image`
and `IsCompact.measurableSet`. -/
lemma measurable_square (r : ℝ) : MeasurableSet (square r) :=
  ((compact_cube r).image project_continuous).measurableSet

/-- Area of a projected disc of radius in `[0, 1/2)`, using
`EuclideanSpace.volume_closedBall_fin_two` on its lift. -/
lemma area_disc {r : ℝ} (h : 0 ≤ r) (hr : r < 1 / 2) :
    volume.real (disc r) = π * r ^ 2 := by
  rw [disc, project_area (isCompact_closedBall _ _) (fun _ hx i => (coords hx i).trans_lt hr),
    Measure.real_def, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal h, ENNReal.toReal_ofReal pi_pos.le, mul_comm]

/-- Area of a projected square of half-side in `[0, 1/2)`, using `Real.volume_Icc_pi`. -/
lemma area_square {r : ℝ} (h : 0 ≤ r) (hr : r < 1 / 2) :
    volume.real (square r) = 4 * r ^ 2 := by
  rw [square, project_area (compact_cube r) (fun _ hx i => (hx i).trans_lt hr),
    cube_eq, Measure.real_def,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _).measure_preimage
      measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi, Fin.prod_univ_two, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ r - -r)]
  ring


/-- The common mass `π/64` of the disc and square after scaling by one eighth. -/
def mass : ℝ := π / 64

/-- For every `0 < ε ≤ 1/128`, there are measurable tests `I` of mass at least
`π/64 - 2ε` and `O` of mass at most `π/64 + 2ε`. For any `d ∈ disc ε`, membership of
`x + d` in `I` implies `x ∈ A`, and `x ∈ A` implies `x + d ∈ O`. -/
def Sandwich (A : Set Torus) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 128 → ∃ I O : Set Torus,
    MeasurableSet I ∧ MeasurableSet O ∧
    mass - 2 * ε ≤ volume.real I ∧ volume.real O ≤ mass + 2 * ε ∧
    ∀ d ∈ disc ε, ∀ x : Torus, (x + d ∈ I → x ∈ A) ∧ (x ∈ A → x + d ∈ O)

private lemma sandwich_of_area (S : ℝ → Set Torus) (hm : ∀ r, MeasurableSet (S r))
    (move : ∀ r ε, ∀ x ∈ S r, ∀ d ∈ disc ε, x + d ∈ S (r + ε))
    (k : ℝ) (hk' : k ≤ 4)
    (area : ∀ {r}, 0 ≤ r → r < 1 / 2 → volume.real (S r) = k * r ^ 2)
    (r : ℝ) (hr : 1 / 128 ≤ r) (hr' : r ≤ 1 / 8) (heq : k * r ^ 2 = mass) :
    Sandwich (S r) := by
  intro ε hε hsmall
  refine ⟨S (r - ε), S (r + ε), hm _, hm _, ?_, ?_, ?_⟩
  · rw [area (by linarith) (by linarith), ← heq]
    have h := mul_le_mul hk' (show 2 * r - ε ≤ 1 / 2 by linarith)
      (by linarith) (by norm_num)
    linarith [mul_le_mul_of_nonneg_right h hε.le]
  · rw [area (by linarith) (by linarith), ← heq]
    have h := mul_le_mul hk' (show 2 * r + ε ≤ 1 / 2 by linarith)
      (by linarith) (by norm_num)
    linarith [mul_le_mul_of_nonneg_right h hε.le]
  · intro d hd x
    refine ⟨fun hx => ?_, fun hx => move r ε x hx d hd⟩
    have hn : -d ∈ disc ε := by
      obtain ⟨v, hv, rfl⟩ := hd
      exact ⟨-v, by simpa [Metric.mem_closedBall] using hv, map_neg project v⟩
    simpa using move (r - ε) ε (x + d) hx (-d) hn

/-- The projected disc of radius `1/8` admits the inner and outer tests at mass `π/64`. -/
theorem disc_sandwich : Sandwich (disc (1 / 8)) := by
  apply sandwich_of_area disc measurable_disc _ π pi_lt_four.le area_disc _
    (by norm_num) le_rfl (by unfold mass; ring)
  rintro r ε _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  simp only [Metric.mem_closedBall, dist_zero_right] at hx hy
  exact ⟨x + y, by rw [Metric.mem_closedBall, dist_zero_right]
                   exact (norm_add_le _ _).trans (add_le_add hx hy), map_add project x y⟩

/-- The projected square of half-side `√π/16` admits the inner and outer tests at
mass `π/64`. -/
theorem square_sandwich : Sandwich (square (√π / 16)) := by
  have hs := Real.sq_sqrt Real.pi_pos.le
  have hp := Real.sqrt_nonneg π
  have hu : √π < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith [pi_lt_four])
  have hl : 1 < √π := by nlinarith [pi_gt_three]
  apply sandwich_of_area square measurable_square _ 4 le_rfl area_square _
    (by linarith) (by linarith) (by unfold mass; linarith)
  rintro r ε _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  refine ⟨x + y, fun i => ?_, map_add project x y⟩
  exact (abs_add_le (x i) (y i)).trans (add_le_add (hx i) (coords hy i))

end MathlibExt.Geometry.CircleSquaring
