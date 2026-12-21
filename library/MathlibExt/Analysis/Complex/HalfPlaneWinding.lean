/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Tactic.FieldSimp

/-!
# Winding once clockwise through two half-planes

Lift the direction of a nonvanishing loop to the principal argument on the upper half and
to the negative of the conjugate's principal argument on the lower half. The lifts meet on
the positive real ray; at the negative ray they differ by a full turn.
-/

@[expose] public noncomputable section

open Set Real unitInterval
open scoped ComplexConjugate

namespace Complex

/-- The loop of directions (arguments modulo `2π`) of a closed complex path `c` based at `z`,
assuming it avoids zero at every parameter.

Sources: L. V. Ahlfors, *Complex Analysis*, 3rd ed., Chapter 4, §2. -/
def directionLoop {z : ℂ} (c : Path z z) (hn : ∀ t, c t ≠ 0) :
    Path (z.arg : Real.Angle) (z.arg : Real.Angle) where
  toFun t := ((c t).arg : Real.Angle)
  continuous_toFun := continuous_iff_continuousAt.mpr fun t =>
    (continuousAt_arg_coe_angle (hn t)).comp c.continuous.continuousAt
  source' := by rw [c.source]
  target' := by rw [c.target]

/-- For a closed plane path avoiding zero at every parameter, its integer winding about zero
is the winding number of its direction loop in the circle of angles of period `2π`.

Sources: L. V. Ahlfors, *Complex Analysis*, 3rd ed., Chapter 4, §2. -/
def directionWinding {z : ℂ} (c : Path z z) (hn : ∀ t, c t ≠ 0) : ℤ :=
  let _twoPiPositive : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  AddCircle.windingNumber (p := 2 * π) (.of (.mk (directionLoop c hn)))

private theorem continuousOn_upperArg {s : Set ℂ} (hn : ∀ z ∈ s, z ≠ 0)
    (hu : ∀ z ∈ s, 0 ≤ z.im) : ContinuousOn arg s := by
  intro z hz
  by_cases h : z ∈ slitPlane
  · exact (continuousAt_arg h).continuousWithinAt
  have hs := mem_slitPlane_iff.not.mp h
  push Not at hs
  exact (continuousWithinAt_arg_of_re_neg_of_im_zero
    (lt_of_le_of_ne hs.1 (fun e => hn z hz (Complex.ext e hs.2))) hs.2).mono hu

/-- A nonvanishing closed path based on the strictly negative real ray goes once clockwise if it
lies in the closed upper half-plane up to a parameter `m : I` strictly between `0` and `1`, is
strictly positive real there, and lies in the closed lower half-plane thereafter. Its direction
loop has integer winding number `−1`; monotonicity of the argument is not required.

Sources: derived here by lifting the argument, as in Ahlfors, *Complex Analysis*, 3rd ed.,
Chapter 4, §2. -/
theorem windingNumber_directionLoop_eq_neg_one {z : ℂ} (c : Path z z) (hn : ∀ t, c t ≠ 0)
    (m : I) (hm : 0 < m ∧ m < 1) (hz : z.re < 0 ∧ z.im = 0)
    (hmid : 0 < (c m).re ∧ (c m).im = 0) (hu : ∀ t ≤ m, 0 ≤ (c t).im)
    (hl : ∀ t, m ≤ t → (c t).im ≤ 0) :
    directionWinding c hn = -1 := by
  let _twoPiPositive : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  let L : I → ℝ := fun t => if t ≤ m then (c t).arg else -(conj (c t)).arg
  have upper {s : Set I} (w : I → ℂ) (hw : Continuous w) (hnw : ∀ t, w t ≠ 0)
      (hs : ∀ t ∈ s, 0 ≤ (w t).im) : ContinuousOn (fun t => (w t).arg) s := by
    apply (continuousOn_upperArg (s := w '' s) ?_ ?_).comp hw.continuousOn (mapsTo_image _ _)
    · rintro _ ⟨t, _, rfl⟩; exact hnw t
    · rintro _ ⟨t, ht, rfl⟩; exact hs t ht
  have hmarg : (c m).arg = 0 := arg_eq_zero_iff.mpr ⟨hmid.1.le, hmid.2⟩
  have hmc : (conj (c m)).arg = 0 := arg_eq_zero_iff.mpr ⟨hmid.1.le, by simp [hmid.2]⟩
  have hL : Continuous L := by
    apply continuous_if_le continuous_id continuous_const (upper c c.continuous hn hu)
    · apply (upper (fun t => conj (c t)) (by fun_prop) (fun t => by simpa using hn t) ?_).neg
      intro t ht; simpa using hl t ht
    · rintro t (rfl : t = m); simp [hmarg, hmc]
  have liftEq : (↑) ∘ (⟨L, hL⟩ : C(I, ℝ)) = directionLoop c hn := by
    funext t
    change ((if t ≤ m then (c t).arg else -(conj (c t)).arg : ℝ) : Real.Angle) = _
    split_ifs <;> simp [directionLoop, arg_conj_coe_angle]
  have degree := AddCircle.windingNumber_eq_div (p := 2 * π) (directionLoop c hn) ⟨L, hL⟩ liftEq
  have hz' : (conj z).arg = π := arg_eq_pi_iff.mpr ⟨hz.1, by simp [hz.2]⟩
  change (_ : ℝ) = (L 1 - L 0) / (2 * π) at degree
  rw [show L 1 = -π by simp [L, not_le.mpr hm.2, c.target, hz'],
    show L 0 = π by simp [L, hm.1.le, c.source, arg_eq_pi_iff.mpr hz]] at degree
  have hd : (-π - π) / (2 * π) = -1 := by field_simp; norm_num
  exact_mod_cast degree.trans hd

end Complex
