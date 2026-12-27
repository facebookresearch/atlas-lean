/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Electromagnetism.KramersKronig
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kramers–Kronig tests for a Debye response

Apply the dispersion theorem to the nonzero response `χ(z) = 1 / (1 - iz)`.

## i. Overview

The pole lies at `-i`. On the real axis the trace is Lipschitz and its
imaginary part is positive at positive frequencies.

## ii. Key results

The two full-line signs differ at frequency one and agree at minus one.
The even half-line kernel gives `-π/4` at minus one. A finite excision
leaves a strictly negative reflected integral. Both the zero-frequency
window limit and the ordinary positive-axis integral give `π/2`.

## iii. Table of contents

- A. A passive response
- B. Signed frequencies
- C. A finite reflected gap
- D. Zero frequency and the static integral

## iv. References

- `WantedExt.Physics.kramers_kronig` in `PhyslibExt.Electromagnetism.KramersKronig`.
-/

open Complex Set MeasureTheory Filter Electromagnetism.KramersKronig
open scoped Topology Real

noncomputable section
namespace DebyeCheck

/-! ## A. A passive response -/

/-- Denominator with its zero in the lower half-plane. -/
private def d (z : ℂ) : ℂ := 1 - z * I

/-- Single-pole response with unit relaxation time and unit static value. -/
private def resp (z : ℂ) : ℂ := (d z)⁻¹

private lemma denom {z : ℂ} (hz : 0 ≤ z.im) : 1 ≤ ‖d z‖ := by
  apply le_trans _ (Complex.re_le_norm (d z))
  simp only [d, sub_re, one_re, mul_I_re]
  linarith

private lemma nonzero {z : ℂ} (hz : 0 ≤ z.im) : d z ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (denom hz))

private lemma holo : DifferentiableOn ℂ resp {z : ℂ | 0 < z.im} := by
  have hd : Differentiable ℂ d := by unfold d; fun_prop
  exact hd.differentiableOn.inv (fun _ hz => nonzero (le_of_lt hz))

private lemma cont : ContinuousOn resp {z : ℂ | 0 ≤ z.im} := by
  have hd : Continuous d := by unfold d; fun_prop
  exact hd.continuousOn.inv₀ (fun _ hz => nonzero hz)

private lemma cross : ∀ z : ℂ, 0 ≤ z.im → resp (-star z) = star (resp z) := by
  intro z _
  simp [resp, d]

private lemma decay : ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
    ∀ z : ℂ, 0 ≤ z.im → ‖resp z‖ ≤ C * (1 + ‖z‖) ^ (-α) := by
  refine ⟨2, 1, zero_lt_two, zero_lt_one, ?_⟩
  intro z hz
  have hsq : ‖z‖ ^ 2 ≤ ‖d z‖ ^ 2 := by
    simp only [← normSq_eq_norm_sq, normSq_apply, d, sub_re, sub_im,
      one_re, one_im, mul_I_re, mul_I_im]
    nlinarith
  have hz' := le_of_sq_le_sq hsq (norm_nonneg (d z))
  have hd : 0 < ‖d z‖ := zero_lt_one.trans_le (denom hz)
  rw [resp, norm_inv, Real.rpow_neg_one, ← div_eq_mul_inv, ← one_div,
    div_le_div_iff₀ hd (by positivity)]
  linarith [denom hz]

private lemma lip : LipschitzWith 1 (fun x : ℝ => resp ↑x) := by
  apply LipschitzWith.mk_one
  intro x y
  have hx : 0 ≤ (x : ℂ).im := by simp
  have hy : 0 ≤ (y : ℂ).im := by simp
  have hn : d y - d x = (↑(x - y)) * I := by
    simp only [d, ofReal_sub]
    ring
  rw [dist_eq_norm, dist_eq_norm, resp, resp, inv_sub_inv (nonzero hx) (nonzero hy),
    hn, norm_div, norm_mul, norm_I, mul_one, norm_real, norm_mul]
  exact div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le (denom hx) (denom hy))

private lemma holder : ∀ a : ℝ, ∃ β L : NNReal, ∃ δ : ℝ, 0 < β ∧ β ≤ 1 ∧ 0 < δ ∧
    HolderOnWith L β (fun x : ℝ => resp ↑x) (Ioo (a - δ) (a + δ)) :=
  fun _ => ⟨1, 1, 1, zero_lt_one, le_rfl, zero_lt_one, lip.holderWith.holderOnWith _⟩

private lemma imag (x : ℝ) : (resp ↑x).im = x / (1 + x ^ 2) := by
  simp [resp, inv_im, normSq_apply, d, pow_two]

private lemma realPart (x : ℝ) : (resp ↑x).re = 1 / (1 + x ^ 2) := by
  simp [resp, inv_re, normSq_apply, d, pow_two]

private lemma passive : ∀ x : ℝ, 0 < x → 0 ≤ (resp ↑x).im := by
  intro x hx
  rw [imag]
  positivity

private lemma loss (x : ℝ) (hx : 0 < x) : (resp ↑x).im / x = 1 / (1 + x ^ 2) := by
  rw [imag]
  have hx' := hx.ne'
  field_simp

private lemma nearZero : ∃ δ : ℝ, 0 < δ ∧
    IntegrableOn (fun x : ℝ => (resp ↑x).im / x) (Ioo 0 δ) := by
  refine ⟨1, zero_lt_one, ?_⟩
  have hc : Continuous (fun x : ℝ => 1 / (1 + x ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_id.pow 2))
      (fun x => by change 1 + x ^ 2 ≠ 0; positivity)
  have hi : IntegrableOn (fun x : ℝ => 1 / (1 + x ^ 2)) (Icc 0 1) :=
    hc.continuousOn.integrableOn_Icc
  refine (hi.mono_set Ioo_subset_Icc_self).congr_fun ?_ measurableSet_Ioo
  intro x hx
  exact (loss x hx.1).symm

/-! ## B. Signed frequencies -/

-- At a negative frequency the gap is still centered at the positive pole.
example : Tendsto (halfPV (fun x => (1 / (1 + x ^ 2)) / (x ^ 2 - (-1) ^ 2)) (-1))
    cutoffs (𝓝 (-π / 4)) := by
  have h := (WantedExt.Physics.kramers_kronig holo cont cross decay holder).2.1
    (-1) (by norm_num)
  simp only [realPart, imag] at h
  rw [show -π * (-1 / (1 + (-1) ^ 2)) / (2 * -1) = -π / 4 by ring] at h
  exact h

-- The two full-line signs are opposite at a positive frequency.
example :
    Tendsto (fullPV (fun x => x / (1 + x ^ 2)) 1) cutoffs (𝓝 (π / 2)) ∧
    Tendsto (fullPV (fun x => 1 / (1 + x ^ 2)) 1) cutoffs (𝓝 (-π / 2)) := by
  have h := (WantedExt.Physics.kramers_kronig holo cont cross decay holder).1 1
  simp only [realPart, imag] at h
  rw [show π * (1 / (1 + (1 : ℝ) ^ 2)) = π / 2 by ring,
    show -π * (1 / (1 + (1 : ℝ) ^ 2)) = -π / 2 by ring] at h
  exact ⟨h.1, h.2.2⟩

-- At frequency −1 the principal value for the odd trace stays positive.
-- The principal value for the even trace changes sign.
example :
    Tendsto (fullPV (fun x => x / (1 + x ^ 2)) (-1)) cutoffs (𝓝 (π / 2)) ∧
    Tendsto (fullPV (fun x => 1 / (1 + x ^ 2)) (-1)) cutoffs (𝓝 (π / 2)) := by
  have h := (WantedExt.Physics.kramers_kronig holo cont cross decay holder).1 (-1)
  simp only [realPart, imag] at h
  rw [show π * (1 / (1 + (-1 : ℝ) ^ 2)) = π / 2 by ring,
    show -π * (-1 / (1 + (-1 : ℝ) ^ 2)) = π / 2 by ring] at h
  exact ⟨h.1, h.2.2⟩

/-! ## C. A finite reflected gap -/

-- At pole 1, excise (1/2, 3/2) from the window of radius 2. The reflected
-- kernel is strictly negative on the gap, so omitting it would give equality.
example :
    fullPV (fun x => 1 / (1 + x ^ 2)) 1 (1 / 2, 2) <
      2 * halfPV (fun x => (1 / (1 + x ^ 2)) / (x ^ 2 - 1 ^ 2)) 1 (1 / 2, 2) := by
  let f : ℝ → ℝ := fun x => 1 / (1 + x ^ 2)
  let K : ℝ → ℝ := fun x => f x / (x - 1)
  let g : ℝ → ℝ := fun x => f x / (x ^ 2 - 1 ^ 2)
  change fullPV f 1 (1 / 2, 2) < 2 * halfPV g 1 (1 / 2, 2)
  have hf : Continuous f :=
    continuous_const.div (continuous_const.add (continuous_id.pow 2))
      (fun x => by change 1 + x ^ 2 ≠ 0; positivity)
  have hK : ∀ x : ℝ, x ≠ 1 → ContinuousAt K x := fun _ hx =>
    hf.continuousAt.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hx)
  have hpair : ∀ x : ℝ, 0 ≤ x → x ≠ 1 → 2 * g x = K x + K (-x) := by
    intro x hx hx1
    have h₁ := sub_ne_zero.mpr hx1
    have h₂ := (add_pos_of_nonneg_of_pos hx zero_lt_one).ne'
    dsimp only [g, K]
    rw [show f (-x) = f x by simp [f], show -x - 1 = -(x + 1) by ring,
      div_neg_eq_neg_div, sq_sub_sq]
    field_simp
    ring
  have hneg (x : ℝ) (hx : 0 ≤ x) : K (-x) < 0 := by
    apply div_neg_of_pos_of_neg
    · dsimp only [f]
      positivity
    · linarith
  have hc : ContinuousOn (fun x => K (-x)) (Icc (1 - 1 / 2) (1 + 1 / 2)) := by
    refine continuousOn_of_forall_continuousAt fun x hx => ?_
    exact (hK (-x) (by linarith [hx.1])).comp continuous_neg.continuousAt
  have hgap : (∫ x in (1 : ℝ) - 1 / 2..1 + 1 / 2, K (-x)) < 0 := by
    have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (g := fun _ => 0) (by norm_num) hc continuousOn_const
      (fun x hx => (hneg x (by linarith [hx.1])).le)
      ⟨1, by norm_num [Set.mem_Icc], hneg 1 zero_le_one⟩
    simpa using h
  have hfold : 2 * halfPV g 1 (1 / 2, 2) = fullPV f 1 (1 / 2, 2) -
      (∫ x in (1 : ℝ) - 1 / 2..1 + 1 / 2, K (-x)) := by
    simpa only [halfPV, fullPV, abs_one, K] using
      (fold_identity (R := 2) (a := 1 - 1 / 2) (b := 1 + 1 / 2) hK hpair zero_lt_one
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  rw [hfold]
  linarith only [hgap]

/-! ## D. Zero frequency and the static integral -/

example : Tendsto (halfPV (fun x => x * (x / (1 + x ^ 2)) / (x ^ 2 - 0 ^ 2)) 0)
    cutoffs (𝓝 (π / 2)) := by
  have h := ((WantedExt.Physics.kramers_kronig holo cont cross decay holder).1 0).2.1
  simp only [realPart, imag] at h
  rw [show π / 2 * (1 / (1 + (0 : ℝ) ^ 2)) = π / 2 by ring] at h
  exact h

-- The passive sum rule recovers the classical integral of 1/(1+x²).
example : (∫ x in Ioi (0 : ℝ), 1 / (1 + x ^ 2)) = π / 2 := by
  have h := ((WantedExt.Physics.kramers_kronig holo cont cross decay holder).2.2
    ⟨passive, nearZero⟩).1
  have h' := congrArg Complex.re h
  have h₀ : (resp 0).re = 1 := by simp [resp, d]
  rw [h₀, ofReal_re] at h'
  have he : EqOn (fun x : ℝ => (resp ↑x).im / x) (fun x => 1 / (1 + x ^ 2)) (Ioi 0) :=
    fun x hx => loss x hx
  rw [setIntegral_congr_fun measurableSet_Ioi he] at h'
  have hp := Real.pi_pos.ne'
  field_simp at h'
  linarith

end DebyeCheck
