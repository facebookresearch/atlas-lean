/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring

/-!
# The double-integral identity for the worm-like chain

For persistence length `ℓp > 0` and contour length `L ≥ 0`, the double interval integral of
`exp (-|s - s'| / ℓp)` equals the Kratky–Porod expression `meanSquareEndToEnd ℓp L`.
The proof splits the inner integral at `s`, evaluates the two exponential integrals, and
integrates their sum using reflection on `[0, L]`.

Sources: O. Kratky and G. Porod, "Röntgenuntersuchung gelöster Fadenmoleküle", Recl. Trav.
Chim. Pays-Bas 68 (1949) 1106–1122; the derivation as stated in A. Tokmakoff, *Concepts in
Biophysical Chemistry* (open textbook, University of Chicago), Section 9.2.
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.WormLikeChainWanted

open MeasureTheory

/-- The Kratky–Porod expression `2 ℓ_p L - 2 ℓ_p² (1 - e^{-L/ℓ_p})`, for arbitrary real `ℓ_p`
and `L`. For `ℓ_p > 0` and `L ≥ 0` it is the mean-square end-to-end distance of a worm-like chain
of contour length `L` and persistence length `ℓ_p` (`integral_norm_endToEnd_sq`). -/
noncomputable def meanSquareEndToEnd (ℓp L : ℝ) : ℝ :=
  2 * ℓp * L - 2 * ℓp ^ 2 * (1 - Real.exp (-L / ℓp))

private theorem exp_neg_div_integral (p a b : ℝ) (hp : p ≠ 0) :
    ∫ x in a..b, Real.exp (-x / p) = p * (Real.exp (-a / p) - Real.exp (-b / p)) := by
  rw [intervalIntegral.integral_comp_neg (fun x : ℝ ↦ Real.exp (x / p)),
    intervalIntegral.integral_comp_div Real.exp hp, integral_exp]
  simp only [smul_eq_mul]
private theorem exp_abs_inner_integral (p L s : ℝ) (hp : p ≠ 0)
    (hs0 : 0 ≤ s) (hsL : s ≤ L) :
    ∫ x in (0 : ℝ)..L, Real.exp (-|s - x| / p) =
      p * (1 - Real.exp (-s / p)) + p * (1 - Real.exp (-(L - s) / p)) := by
  have hc : Continuous (fun x : ℝ ↦ Real.exp (-|s - x| / p)) :=
    (((continuous_const.sub continuous_id).abs.neg).div_const p).rexp
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 s) (hc.intervalIntegrable s L)]
  have hleft : ∫ x in (0 : ℝ)..s, Real.exp (-|s - x| / p) =
      p * (1 - Real.exp (-s / p)) := by
    calc
      ∫ x in (0 : ℝ)..s, Real.exp (-|s - x| / p) =
          ∫ x in (0 : ℝ)..s, Real.exp (-(s - x) / p) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le hs0] at hx
        dsimp only
        rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]
      _ = ∫ x in (0 : ℝ)..s, Real.exp (-x / p) := by
        rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ Real.exp (-x / p)) s]
        simp
      _ = p * (1 - Real.exp (-s / p)) := by
        rw [exp_neg_div_integral p 0 s hp]
        simp
  have hright : ∫ x in s..L, Real.exp (-|s - x| / p) =
      p * (1 - Real.exp (-(L - s) / p)) := by
    calc
      ∫ x in s..L, Real.exp (-|s - x| / p) =
          ∫ x in s..L, Real.exp (-(x - s) / p) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le hsL] at hx
        dsimp only
        rw [abs_sub_comm s x, abs_of_nonneg (sub_nonneg.mpr hx.1)]
      _ = ∫ x in (0 : ℝ)..(L - s), Real.exp (-x / p) := by
        rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ Real.exp (-x / p)) s]
        simp
      _ = p * (1 - Real.exp (-(L - s) / p)) := by
        rw [exp_neg_div_integral p 0 (L - s) hp]
        simp
  rw [hleft, hright]

/-- **The double-integral identity** (Kratky and Porod 1949). For `ℓ_p > 0` and `L ≥ 0`,
`∫_0^L ∫_0^L e^{-|s - s'|/ℓ_p} ds' ds = 2 ℓ_p L - 2 ℓ_p² (1 - e^{-L/ℓ_p})`. Tokmakoff,
Section 9.2, defines the tangent correlation as `g(s) = ⟨t(0) · t(s)⟩ = exp[-|s|/ℓ_p]`
(Eq. (9.2.1)) and gives this value for `⟨R²⟩`; only the middle line of its derivation prints the
integrand as `e^{-(s - s')/ℓ_p}`, without the absolute value.

Source: Kratky and Porod (1949); Tokmakoff, Section 9.2. -/
public theorem integral_integral_exp_abs (ℓp L : ℝ) (hℓp : 0 < ℓp) (hL : 0 ≤ L) :
    ∫ s in (0 : ℝ)..L, ∫ s' in (0 : ℝ)..L, Real.exp (-|s - s'| / ℓp) =
      meanSquareEndToEnd ℓp L := by
  have hp : ℓp ≠ 0 := ne_of_gt hℓp
  have hc : Continuous (fun s : ℝ ↦ ℓp * (1 - Real.exp (-s / ℓp))) :=
    continuous_const.mul (continuous_const.sub ((continuous_id.neg.div_const ℓp).rexp))
  have hr : Continuous (fun s : ℝ ↦ ℓp * (1 - Real.exp (-(L - s) / ℓp))) :=
    hc.comp (continuous_const.sub continuous_id)
  have hinner : ∫ s in (0 : ℝ)..L, ∫ s' in (0 : ℝ)..L, Real.exp (-|s - s'| / ℓp) =
      ∫ s in (0 : ℝ)..L,
        ℓp * (1 - Real.exp (-s / ℓp)) + ℓp * (1 - Real.exp (-(L - s) / ℓp)) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hL] at hs
    exact exp_abs_inner_integral ℓp L s hp hs.1 hs.2
  have hreflect : ∫ s in (0 : ℝ)..L, ℓp * (1 - Real.exp (-(L - s) / ℓp)) =
      ∫ s in (0 : ℝ)..L, ℓp * (1 - Real.exp (-s / ℓp)) := by
    rw [intervalIntegral.integral_comp_sub_left
      (fun s : ℝ ↦ ℓp * (1 - Real.exp (-s / ℓp))) L]
    simp
  have he : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-s / ℓp)) volume 0 L :=
    ((continuous_id.neg.div_const ℓp).rexp).intervalIntegrable 0 L
  rw [hinner, intervalIntegral.integral_add (hc.intervalIntegrable 0 L)
    (hr.intervalIntegrable 0 L), hreflect, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const he,
    intervalIntegral.integral_const, exp_neg_div_integral ℓp 0 L hp]
  simp only [sub_zero, smul_eq_mul, neg_zero, zero_div, Real.exp_zero, meanSquareEndToEnd]
  ring

end WantedExt.Biology.Biophysics.WormLikeChainWanted
