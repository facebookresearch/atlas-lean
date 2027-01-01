/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.TwoPhaseSquare.Sine
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The selected level of the square ground state

The squared gradient crosses one half along straight segments. Both sides have positive
area, and the separating level has zero area.
-/

open MeasureTheory Set Filter Topology Function Real InnerProductSpace
open scoped ContDiff RealInnerProductSpace

noncomputable section
namespace MathlibExt.Analysis.TwoPhaseSquare

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "e₀" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e₁" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-- The part of the open square where the squared norm of the sine gradient exceeds one half. -/
@[expose] public def high : Set E := square ∩ {x | 1 / 2 < ‖gradient sine x‖ ^ 2}

/-- The region of high squared gradient is open. -/
public lemma high_open : IsOpen high := by
  have hd : Continuous (gradient sine) :=
    (toDual ℝ E).symm.continuous.comp (sine_smooth.continuous_fderiv (by simp))
  exact square_open.inter (isOpen_lt continuous_const (hd.norm.pow 2))

/-- The squared gradient of the sine product as a double-angle expression. -/
public lemma sine_norm (x : E) :
    ‖gradient sine x‖ ^ 2 = (1 - cos (2 * x 0) * cos (2 * x 1)) / 2 := by
  have he (i : Fin 2) : gradient sine x i = fderiv ℝ sine x (EuclideanSpace.single i 1) := by
    rw [← inner_gradient_left, EuclideanSpace.inner_single_right]
    simp
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, he 0, he 1, (sine_partials x).1,
    (sine_partials x).2, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow, mul_pow,
    sin_sq, sin_sq, cos_two_mul, cos_two_mul]
  ring

/-- The high region has positive area strictly less than that of the open square. -/
public lemma high_area : 0 < volume.real high ∧ volume.real high < volume.real square := by
  have hπ := pi_pos
  have h1 : π / 2 ∈ Ioo (0 : ℝ) π := ⟨by linarith, by linarith⟩
  have h2 : π / 8 ∈ Ioo (0 : ℝ) π := ⟨by linarith, by linarith⟩
  let p : E := (π / 2) • e₀ + (π / 8) • e₁
  have e₀' : p 0 = π / 2 := by simp [p]
  have e₁' : p 1 = π / 8 := by simp [p]
  have hp : p ∈ high := by
    refine ⟨⟨e₀'.symm ▸ h1, e₁'.symm ▸ h2⟩, ?_⟩
    change 1 / 2 < ‖gradient sine p‖ ^ 2
    rw [sine_norm, e₀', e₁', show 2 * (π / 2) = π by ring, cos_pi]
    linarith [cos_pos_of_mem_Ioo (show 2 * (π / 8) ∈ Ioo (-(π / 2)) (π / 2) from
      ⟨by linarith, by linarith⟩)]
  have hfin : volume square ≠ ⊤ := square_bounded.measure_lt_top.ne
  refine ⟨ENNReal.toReal_pos (high_open.measure_pos volume ⟨p, hp⟩).ne'
    (measure_ne_top_of_subset inter_subset_left hfin), ?_⟩
  let W := square ∩ {x | ‖gradient sine x‖ ^ 2 < 1 / 2}
  have hd : Continuous (gradient sine) :=
    (toDual ℝ E).symm.continuous.comp (sine_smooth.continuous_fderiv (by simp))
  have hw : IsOpen W := square_open.inter (isOpen_lt (hd.norm.pow 2) continuous_const)
  have hne : W.Nonempty := by
    let z : E := WithLp.toLp 2 (fun _ => π / 2)
    refine ⟨z, ⟨h1, h1⟩, ?_⟩
    change ‖gradient sine z‖ ^ 2 < 1 / 2
    rw [sine_norm]
    change (1 - cos (2 * (π / 2)) * cos (2 * (π / 2))) / 2 < 1 / 2
    rw [show 2 * (π / 2) = π by ring, cos_pi]
    norm_num
  have hsub : W ⊆ square \ high := fun x hx => ⟨hx.1, fun he =>
    (not_lt.mpr (show ‖gradient sine x‖ ^ 2 < 1 / 2 from hx.2).le) he.2⟩
  have hpos : 0 < volume.real (square \ high) := ENNReal.toReal_pos
    ((hw.measure_pos volume hne).trans_le (measure_mono hsub)).ne'
    (measure_ne_top_of_subset sdiff_subset hfin)
  rwa [measureReal_sdiff (show high ⊆ square from inter_subset_left) high_open.measurableSet hfin,
    sub_pos] at hpos

private lemma cos_ne_ae (i : Fin 2) : ∀ᵐ x : E ∂volume, cos (2 * x i) ≠ 0 := by
  have h : ∀ᵐ t : ℝ ∂volume, cos (2 * t) ≠ 0 := by
    have he : ∀ᵐ t : ℝ ∂volume, ∀ k : ℤ, t ≠ (2 * k + 1) * π / 4 :=
      ae_all_iff.mpr fun k => volume.ae_ne _
    filter_upwards [he] with t ht
    intro hcos
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcos
    exact ht k (by linarith)
  have hp := Measure.quasiMeasurePreserving_eval (fun _ : Fin 2 => (volume : Measure ℝ)) i
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin 2)).quasiMeasurePreserving.ae (hp.ae h)

/-- The squared norm of the zero-extended sine gradient differs from one half almost everywhere. -/
public lemma level_null :
    ∀ᵐ x ∂volume, ‖square.indicator (gradient sine) x‖ ^ 2 ≠ 1 / 2 := by
  filter_upwards [cos_ne_ae 0, cos_ne_ae 1] with x hx hy
  by_cases h : x ∈ square
  · rw [indicator_of_mem h, sine_norm]
    intro e
    exact mul_ne_zero hx hy (by linarith)
  · rw [indicator_of_notMem h]
    norm_num

end MathlibExt.Analysis.TwoPhaseSquare
