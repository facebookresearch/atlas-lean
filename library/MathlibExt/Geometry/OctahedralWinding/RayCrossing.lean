/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

/-!
# A clockwise turn

A fixed complex multiplier can keep finitely many nonzero starting
points off the real axis. After one clockwise turn each point has
crossed the positive real ray exactly once, with negative derivative
of the imaginary part at the crossing.
-/

noncomputable section

open Set Complex
open scoped ContDiff Real

namespace MathlibExt.Geometry.OctahedralWinding

/-- The clockwise unit multiplier for a turn of period three. -/
@[expose] public def turn (s : ℝ) : ℂ := exp ((-2 * (π : ℂ) / 3 * I) * s)

/-- Each turn multiplier is nonzero, by `Complex.exp_ne_zero`. -/
public theorem turn_ne (s : ℝ) : turn s ≠ 0 := exp_ne_zero _

/-- The multiplier at zero is the identity. -/
@[simp] public lemma turn_zero : turn 0 = 1 := by simp [turn]

/-- After three time units the multiplier is the identity, by
`Complex.exp_two_pi_mul_I`. -/
@[simp] public lemma turn_three : turn 3 = 1 := by
  simp only [turn, ofReal_ofNat]
  rw [show (-2 * (π : ℂ) / 3 * I) * 3 = -(2 * π * I) by ring, exp_neg,
    exp_two_pi_mul_I, inv_one]

/-- Successive turns multiply, by `Complex.exp_add`. -/
public theorem turn_add (s t : ℝ) : turn (s + t) = turn s * turn t := by
  rw [turn, ofReal_add, mul_add, exp_add]
  rfl

/-- Choose a single nonzero complex factor so that none of a finite family
of nonzero points starts on the real axis. -/
public theorem choose_factor {α : Type} (s : Finset α) (z : α → ℂ) (hz : ∀ x ∈ s, z x ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x ∈ s, (c * z x).im ≠ 0 := by
  obtain ⟨t, ht⟩ := (s.finite_toSet.image (fun x => -(z x).im / (z x).re)).exists_notMem
  refine ⟨1 + t * I, fun e => ?_, fun x hx h => ?_⟩
  · simpa using congrArg re e
  have h : (z x).im + t * (z x).re = 0 := by simpa [mul_im, mul_re] using h
  by_cases he : (z x).re = 0
  · rw [he, mul_zero, add_zero] at h
    exact hz x hx (Complex.ext he h)
  exact ht ⟨x, hx, (div_eq_iff he).mpr (by linarith)⟩

private lemma turn_inj {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 3) (ht : t ∈ Ioo (0 : ℝ) 3)
    (e : turn s = turn t) : s = t := by
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.mp e
  have h := congrArg im hm
  simp only [neg_mul, mul_im, mul_re, div_ofNat_re, neg_re, re_ofNat, ofReal_re, im_ofNat,
    ofReal_im, mul_zero, sub_zero, I_re, div_ofNat_im, neg_im, zero_mul, add_zero, neg_zero,
    zero_div, I_im, mul_one, sub_self, zero_add, add_im, intCast_re, intCast_im] at h
  have he : s = t - 3 * m := by
    apply mul_left_cancel₀ Real.pi_ne_zero
    linarith
  have ha : -1 < m := by exact_mod_cast (show (-1 : ℝ) < m by linarith [ht.1, hs.2])
  have hb : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by linarith [hs.1, ht.2])
  have hm0 : m = 0 := by omega
  simpa [hm0] using he

private lemma point_on_ray {z : ℂ} (hz : z.im ≠ 0) :
    ∃ t ∈ Ioo (0 : ℝ) 3, turn t * z = ↑‖z‖ := by
  let s := 3 * z.arg / (2 * π)
  have h : turn s * z = ↑‖z‖ := by
    have e : (-2 * (π : ℂ) / 3 * I) * s = -(↑z.arg * I) := by
      dsimp [s]
      push_cast
      field_simp
    rw [turn, e, exp_neg]
    conv_lhs => rhs; rw [← norm_mul_exp_arg_mul_I z]
    rw [mul_comm _ (exp _), inv_mul_cancel_left₀ (exp_ne_zero _)]
  have hn : s ≠ 0 := by
    intro e
    rw [e, turn_zero, one_mul] at h
    exact hz (by simpa using congrArg im h)
  have lo : -3 < s := (lt_div_iff₀ (by positivity : 0 < 2 * π)).mpr
    (by linarith [neg_pi_lt_arg z, Real.pi_pos])
  have hi : s < 3 := (div_lt_iff₀ (by positivity : 0 < 2 * π)).mpr
    (by linarith [arg_le_pi z, Real.pi_pos])
  rcases hn.lt_or_gt with hneg | hpos
  · exact ⟨s + 3, ⟨by linarith, by linarith⟩, by simpa [turn_add] using h⟩
  exact ⟨s, ⟨hpos, hi⟩, h⟩

/-- Each starting point off the real axis has a unique positive-ray crossing
on the closed interval from zero to three. The crossing is interior. -/
public theorem ray_cross {z : ℂ} (hz : z.im ≠ 0) :
    ∃ t ∈ Ioo (0 : ℝ) 3, ∀ s ∈ Icc (0 : ℝ) 3,
      (0 < (turn s * z).re ∧ (turn s * z).im = 0) ↔ s = t := by
  obtain ⟨t, ht, he⟩ := point_on_ray hz
  have h0 : z ≠ 0 := fun e => hz (by rw [e, zero_im])
  refine ⟨t, ht, fun s hs => ⟨fun h => ?_, ?_⟩⟩
  · have hs' : s ∈ Ioo (0 : ℝ) 3 :=
      ⟨hs.1.lt_of_ne fun e => hz (by simpa [← e] using h.2),
       hs.2.lt_of_ne fun e => hz (by simpa [e] using h.2)⟩
    have hr : turn s * z = ((turn s * z).re : ℂ) := Complex.ext rfl (by simp [h.2])
    have hn : ‖turn s‖ = 1 := by simp [turn, norm_exp]
    apply turn_inj hs' ht
    apply mul_right_cancel₀ h0
    rw [he]
    have hp := congrArg norm hr
    rw [norm_mul, hn, one_mul, Complex.norm_of_nonneg h.1.le] at hp
    exact hr.trans (by rw [hp])
  rintro rfl
  rw [he]
  exact ⟨norm_pos_iff.mpr h0, rfl⟩

/-- The imaginary coordinate under a clockwise turn has derivative
`-(2π/3)` times the instantaneous real coordinate. -/
public theorem turn_deriv (z : ℂ) (s : ℝ) :
    HasDerivAt (fun t => (turn t * z).im) (-(2 * π / 3) * (turn s * z).re) s := by
  let c := -2 * (π : ℂ) / 3 * I
  have H := (((hasDerivAt_id' s).ofReal_comp.const_mul c).cexp.mul_const z)
  convert Complex.imCLM.hasFDerivAt.comp_hasDerivAt s H using 1
  · rfl
  simp [turn, c, mul_re, mul_im]
  ring

end MathlibExt.Geometry.OctahedralWinding
