/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Monotone.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The first derivative test for oscillatory integrals

The fundamental theorem bounds the integral weighted by the phase derivative on every
subinterval. The second mean value inequality removes this weight using its monotone
reciprocal. The argument uses only a continuous first derivative.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory intervalIntegral
open scoped Interval

namespace VanDerCorput

/-- The oscillating kernel of a real phase. -/
def wave (u : ℝ → ℝ) (x : ℝ) := Complex.exp ((u x : ℂ) * Complex.I)

/-- The kernel has unit norm. -/
@[simp]
lemma norm_wave (u : ℝ → ℝ) (x : ℝ) : ‖wave u x‖ = 1 := by
  simp [wave, Complex.norm_exp]

variable {a b t : ℝ} {u v : ℝ → ℝ}

/-- A continuous real phase gives a continuous kernel. -/
lemma wave_continuousOn (hu : ContinuousOn u (Icc a b)) : ContinuousOn (wave u) (Icc a b) :=
  Complex.continuous_exp.comp_continuousOn
    ((Complex.continuous_ofReal.comp_continuousOn hu).mul continuousOn_const)

/-- A nonvanishing continuous function on an interval has constant sign. -/
lemma constant_sign (hab : a ≤ b) (hv : ContinuousOn v (Icc a b))
    (hn : ∀ x ∈ Icc a b, v x ≠ 0) :
    (∀ x ∈ Icc a b, 0 < v x) ∨ (∀ x ∈ Icc a b, v x < 0) := by
  rcases lt_or_gt_of_ne (hn a (left_mem_Icc.mpr hab)) with ha | ha
  · right
    intro x hx
    by_contra! hp
    obtain ⟨y, hy, hzero⟩ := intermediate_value_Icc hx.1
      (hv.mono (Icc_subset_Icc le_rfl hx.2)) (show (0 : ℝ) ∈ Icc (v a) (v x) from ⟨ha.le, hp⟩)
    exact hn y (Icc_subset_Icc le_rfl hx.2 hy) hzero
  · left
    intro x hx
    by_contra! hp
    obtain ⟨y, hy, hzero⟩ := intermediate_value_Icc' hx.1
      (hv.mono (Icc_subset_Icc le_rfl hx.2)) (show (0 : ℝ) ∈ Icc (v x) (v a) from ⟨hp, ha.le⟩)
    exact hn y (Icc_subset_Icc le_rfl hx.2 hy) hzero

private lemma unweight {F : ℝ → ℂ} (hab : a ≤ b)
    (hF : ContinuousOn F (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hpos : ∀ x ∈ Icc a b, 0 < v x)
    (hsmall : ∀ x ∈ Icc a b, (v x)⁻¹ ≤ t)
    (hm : MonotoneOn v (Icc a b) ∨ AntitoneOn v (Icc a b))
    (hint : ∀ c d : ℝ, a ≤ c → c ≤ d → d ≤ b → ‖∫ x in c..d, v x • F x‖ ≤ 2) :
    ‖∫ x in a..b, F x‖ ≤ 2 * t := by
  let w := fun x => (v x)⁻¹
  let g := fun x => v x • F x
  have hi : IntervalIntegrable g volume a b := (hv.smul hF).intervalIntegrable_of_Icc hab
  have hn (x) (hx : x ∈ Icc a b) : 0 ≤ w x := (inv_pos.mpr (hpos x hx)).le
  have he : (∫ x in a..b, F x) = ∫ x in a..b, w x • g x := by
    apply integral_congr
    rw [uIcc_of_le hab]
    intro x hx
    exact (inv_smul_smul₀ (hpos x hx).ne' (F x)).symm
  rw [he, mul_comm 2]
  rcases hm with hm | hm
  · have hw : AntitoneOn w (Icc a b) := fun x hx y hy h =>
      (inv_le_inv₀ (hpos y hy) (hpos x hx)).mpr (hm hx hy h)
    obtain ⟨z, hz, hz'⟩ := exists_le_const_mul_norm_intervalIntegral_of_nonneg_of_antitoneOn
      hab (hn b (right_mem_Icc.mpr hab)) hw hi
    exact hz'.trans (mul_le_mul (hsmall a (left_mem_Icc.mpr hab)) (hint a z le_rfl hz.1 hz.2)
      (norm_nonneg _) ((hn a (left_mem_Icc.mpr hab)).trans (hsmall a (left_mem_Icc.mpr hab))))
  · have hw : MonotoneOn w (Icc a b) := fun x hx y hy h =>
      (inv_le_inv₀ (hpos x hx) (hpos y hy)).mpr (hm hx hy h)
    obtain ⟨z, hz, hz'⟩ := exists_le_const_mul_norm_intervalIntegral_of_nonneg_of_monotoneOn
      hab (hn a (left_mem_Icc.mpr hab)) hw hi
    exact hz'.trans (mul_le_mul (hsmall b (right_mem_Icc.mpr hab)) (hint z b hz.1 hz.2 le_rfl)
      (norm_nonneg _) ((hn b (right_mem_Icc.mpr hab)).trans (hsmall b (right_mem_Icc.mpr hab))))

private lemma weighted (hab : a ≤ b) (hu : ContinuousOn u (Icc a b))
    (hv : ContinuousOn v (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt u (v x) x) :
    ‖∫ x in a..b, v x • wave u x‖ ≤ 2 := by
  have he := wave_continuousOn hu
  have hi : IntervalIntegrable (fun x => v x • wave u x) volume a b :=
    (hv.smul he).intervalIntegrable_of_Icc hab
  have hder (x) (hx : x ∈ Ioo a b) :
      HasDerivAt (wave u) ((v x • wave u x) * Complex.I) x := by
    unfold wave
    rw [Complex.real_smul]
    convert ((hd x hx).ofReal_comp.mul_const Complex.I).cexp using 1
    ring
  have h := integral_eq_sub_of_hasDerivAt_of_le hab he hder (hi.mul_const Complex.I)
  rw [intervalIntegral.integral_mul_const] at h
  have hn := congrArg norm h
  rw [norm_mul, Complex.norm_I, mul_one] at hn
  exact hn.trans_le ((norm_sub_le _ _).trans (by norm_num))

/-- Let `u` and `v` be continuous on `[a, b]` with `a ≤ b` and `u' = v` on the interior.
If `v` is monotone in either direction and `1 ≤ t * |v|` throughout the interval,
the integral of the kernel has norm at most `2 * t`. This constant is derived here
using the second integral mean value inequality without differentiating `v`. -/
theorem first_derivative (hab : a ≤ b) (hu : ContinuousOn u (Icc a b))
    (hv : ContinuousOn v (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt u (v x) x)
    (hm : MonotoneOn v (Icc a b) ∨ AntitoneOn v (Icc a b))
    (hl : ∀ x ∈ Icc a b, 1 ≤ t * |v x|) : ‖∫ x in a..b, wave u x‖ ≤ 2 * t := by
  have hbound (c d : ℝ) (hc : a ≤ c) (hcd : c ≤ d) (hd' : d ≤ b) :
      ‖∫ x in c..d, v x • wave u x‖ ≤ 2 :=
    weighted hcd (hu.mono (Icc_subset_Icc hc hd')) (hv.mono (Icc_subset_Icc hc hd'))
      (fun x hx => hd x (Ioo_subset_Ioo hc hd' hx))
  have hn (x) (hx : x ∈ Icc a b) : v x ≠ 0 := by
    intro he
    have := hl x hx
    norm_num [he] at this
  rcases constant_sign hab hv hn with hp | hn
  · refine unweight hab (wave_continuousOn hu) hv hp ?_ hm hbound
    intro x hx
    rw [inv_le_iff_one_le_mul₀ (hp x hx)]
    simpa only [abs_of_pos (hp x hx)] using hl x hx
  · have hp (x) (hx : x ∈ Icc a b) : 0 < -v x := neg_pos.mpr (hn x hx)
    refine unweight (v := fun x => -v x) hab (wave_continuousOn hu) hv.neg hp ?_ ?_ ?_
    · intro x hx
      rw [inv_le_iff_one_le_mul₀ (hp x hx)]
      simpa only [abs_of_neg (hn x hx)] using hl x hx
    · exact hm.symm.imp AntitoneOn.neg MonotoneOn.neg
    · intro c d hc hcd hd'
      simpa only [neg_smul, intervalIntegral.integral_neg, norm_neg] using hbound c d hc hcd hd'

end VanDerCorput
