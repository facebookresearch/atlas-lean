/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.UnivalentClassSSharedDefs
public import Mathlib.Analysis.Complex.Basic
import MathlibExt.Analysis.Complex.SchwarzPick
import MathlibExt.Analysis.Complex.InjectiveHolomorphic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Normalization at a point of the disk

For an interior anchor, bound the derivative and boundary depth in the shifted
coordinate at points of the unit disk within four boundary depths of the anchor.
-/

@[expose] public section

open Metric Set Filter
open scoped ComplexConjugate Topology
open MathlibExt.Analysis.UnivalentClassSShared
open MathlibExt.Analysis.Complex.SchwarzPick

namespace Complex

/-- The disk automorphism taking `a` to the origin, for `‖a‖ < 1`. -/
noncomputable def diskShift (a z : ℂ) := (z - a) / (1 - conj a * z)

namespace diskShift

variable {a z : ℂ} {f : ℂ → ℂ}

/-- For `‖a‖ < 1`, `diskShift a` maps the open unit disk into itself. -/
theorem mapsTo (ha : ‖a‖ < 1) : MapsTo (diskShift a) (ball 0 1) (ball 0 1) :=
  fun _ hz => mem_ball_zero_iff.mpr (schwarzPick_mobius_lt_one (mem_ball_zero_iff.mp hz) ha)

/-- For `‖a‖ < 1`, `diskShift (-a)` is a left inverse of `diskShift a` on the open unit disk. -/
theorem leftInvOn (ha : ‖a‖ < 1) : LeftInvOn (diskShift (-a)) (diskShift a) (ball 0 1) := by
  intro z hz
  simpa [diskShift, star_def] using schwarzPick_psi_phi (mem_ball_zero_iff.mp hz) ha

private theorem hasDerivAt (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    HasDerivAt (diskShift a) ((1 - (‖a‖ : ℂ) ^ 2) / (1 - conj a * z) ^ 2) z := by
  have hd : 1 - conj a * z ≠ 0 := schwarzPick_denom_ne_zero hz ha
  have h := HasDerivAt.fun_div ((hasDerivAt_id' z).sub_const a)
    (((hasDerivAt_id' z).const_mul (conj a)).const_sub 1) hd
  convert h using 1
  · rfl
  rw [← ofReal_pow, ← normSq_eq_norm_sq, normSq_eq_conj_mul_self]
  ring

/-- For `‖a‖ < 1`, `diskShift a` is complex differentiable on the open unit disk. -/
theorem differentiableOn (ha : ‖a‖ < 1) : DifferentiableOn ℂ (diskShift a) (ball 0 1) :=
  fun _ hz => (hasDerivAt ha (mem_ball_zero_iff.mp hz)).differentiableAt.differentiableWithinAt

/-- If `‖a‖ < 1`, `‖z‖ < 1`, and `‖z - a‖ ≤ 4 (1 - ‖a‖)`, the derivative of the shift at
`z` has norm at least `1 / (36 (1 - ‖a‖))`. The boundary depth of `diskShift a z` is at most
`4 (1 - ‖z‖) / (1 - ‖a‖)`. -/
theorem local_bounds (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) (h : ‖z - a‖ ≤ 4 * (1 - ‖a‖)) :
    1 ≤ 36 * (1 - ‖a‖) * ‖deriv (diskShift a) z‖ ∧
      (1 - ‖diskShift a z‖) * (1 - ‖a‖) ≤ 4 * (1 - ‖z‖) := by
  have ha2 := pow_lt_one₀ (norm_nonneg a) ha (by decide : 2 ≠ 0)
  have hd : 0 < ‖1 - conj a * z‖ := norm_pos_iff.mpr (schwarzPick_denom_ne_zero hz ha)
  have he : ‖1 - conj a * a‖ = 1 - ‖a‖ ^ 2 := by
    rw [← normSq_eq_conj_mul_self, ← ofReal_one, ← ofReal_sub, norm_real,
      normSq_eq_norm_sq, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ha2)]
  have hb : ‖1 - conj a * z‖ ≤ 6 * (1 - ‖a‖) := by
    rw [show 1 - conj a * z = (1 - conj a * a) - conj a * (z - a) by ring]
    refine (norm_sub_le _ _).trans ?_
    rw [he, norm_mul, norm_conj]
    nlinarith [mul_le_of_le_one_left (norm_nonneg (z - a)) ha.le, sq_nonneg (1 - ‖a‖)]
  have hlow : 1 - ‖a‖ ≤ ‖1 - conj a * z‖ := by
    refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [norm_one, norm_mul, norm_conj]
    exact sub_le_sub_left (mul_le_of_le_one_right (norm_nonneg _) hz.le) _
  constructor
  · rw [(hasDerivAt ha hz).deriv, norm_div, norm_pow, ← ofReal_pow, ← ofReal_one,
      ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ha2),
      ofReal_one, ← mul_div_assoc, le_div_iff₀ (pow_pos hd 2)]
    nlinarith [pow_le_pow_left₀ hd.le hb 2, mul_nonneg (sub_pos.mpr ha).le
      (sub_nonneg.mpr (pow_le_of_le_one (norm_nonneg _) ha.le (by decide : 2 ≠ 0)))]
  · have heq := schwarzPick_normSq_key z a
    simp only [star_def, normSq_eq_norm_sq] at heq
    have hlt : ‖diskShift a z‖ < 1 := schwarzPick_mobius_lt_one hz ha
    have hsq : (1 - ‖diskShift a z‖ ^ 2) * ‖1 - conj a * z‖ ^ 2 =
        (1 - ‖z‖ ^ 2) * (1 - ‖a‖ ^ 2) := by
      rw [diskShift, norm_div, div_pow, sub_mul, one_mul, div_mul_cancel₀ _ (pow_pos hd 2).ne']
      exact heq
    apply le_of_mul_le_mul_right _ (sub_pos.mpr ha)
    calc
      _ ≤ (1 - ‖diskShift a z‖ ^ 2) * ‖1 - conj a * z‖ ^ 2 := by
        rw [mul_assoc, ← sq]
        gcongr
        · nlinarith [norm_nonneg (diskShift a z)]
        · exact pow_le_of_le_one (norm_nonneg _) hlt.le (by decide : 2 ≠ 0)
      _ = _ := hsq
      _ ≤ _ := by
        rw [show 4 * (1 - ‖z‖) * (1 - ‖a‖) = (2 * (1 - ‖z‖)) * (2 * (1 - ‖a‖)) by ring]
        exact mul_le_mul (by nlinarith [sq_nonneg (1 - ‖z‖)])
          (by nlinarith [sq_nonneg (1 - ‖a‖)]) (sub_pos.mpr ha2).le (by linarith)

/-- For normalized univalent `f` and `‖a‖ < 1`, there is a normalized univalent `F` such
that, for every `‖z‖ < 1`, the norm of `f' z` is the product of `(1 - ‖a‖²) ‖f' a‖`,
the norm of `F'` at `diskShift a z`, and the norm of the shift derivative at `z`. -/
theorem exists_normalization (hf : IsNormalizedUnivalent f) (ha : ‖a‖ < 1) :
    ∃ F : ℂ → ℂ, IsNormalizedUnivalent F ∧ ∀ z ∈ ball (0 : ℂ) 1,
      ‖deriv f z‖ = ((1 - ‖a‖ ^ 2) * ‖deriv f a‖) *
        ‖deriv F (diskShift a z)‖ * ‖deriv (diskShift a) z‖ := by
  have ha' : ‖-a‖ < 1 := by simpa
  have hd := differentiableOn ha'
  have hi := (leftInvOn ha').injOn
  have hm := mapsTo ha'
  let c : ℂ := ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * deriv f a
  have hp := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) ha (by decide : 2 ≠ 0))
  have hn : c ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hp.ne')
    (deriv_ne_zero_of_injOn isOpen_ball hf.1 hf.2.1 (mem_ball_zero_iff.mpr ha))
  let F (z : ℂ) := (f (diskShift (-a) z) - f a) / c
  have hF : DifferentiableOn ℂ F (ball 0 1) :=
    DifferentiableOn.div_const ((hf.1.comp hd hm).sub_const (f a)) c
  have he : diskShift (-a) 0 = a := by simp [diskShift]
  refine ⟨F, ⟨hF, ?_, by simp [F, he], ?_⟩, ?_⟩
  · intro x hx y hy hxy
    exact hi hx hy (hf.2.1 (hm hx) (hm hy) (sub_left_inj.mp ((div_left_inj₀ hn).mp hxy)))
  · have h := (hf.1.hasDerivAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr ha))).comp_of_eq
      0 (hasDerivAt ha' (by simp : ‖(0 : ℂ)‖ < 1)) he.symm
    have hd0 : HasDerivAt F (c / c) 0 := by
      simpa [F, c, Function.comp_def, mul_comm] using
        HasDerivAt.div_const (h.sub_const (f a)) c
    rw [hd0.deriv, div_self hn]
  intro z hz
  have H := (hF.hasDerivAt (isOpen_ball.mem_nhds (mapsTo ha hz))).comp z
    ((differentiableOn ha).hasDerivAt (isOpen_ball.mem_nhds hz))
  have heq : (fun t => f t) =ᶠ[𝓝 z] fun t => c * (F ∘ diskShift a) t + f a := by
    filter_upwards [isOpen_ball.mem_nhds hz] with t ht
    simp only [Function.comp_apply, F, leftInvOn ha ht, mul_div_cancel₀ _ hn, sub_add_cancel]
  have he' := (((HasDerivAt.const_mul c H).add_const (f a)).congr_of_eventuallyEq heq).deriv
  rw [he']
  simp only [c, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hp, mul_assoc]

end diskShift
end Complex
