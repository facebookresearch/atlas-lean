/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.KusminLandau

/-!
# Exponential sums with decreasing first differences

Reversing a finite interval turns the steps of a decreasing convex phase
into the positive nondecreasing steps in the Kusmin–Landau bound.
-/

public section

open Finset Real
open scoped FourierTransform

namespace MathlibExt.NumberTheory.SquarefreeBinomial

/-- For a real sequence with nonincreasing differences
`f i - f (i+1)` in `[L, 1/2]` for `a ≤ i ≤ b`, where `0 < L` and `a ≤ b`, the sum of
`exp(2πi f(j))` over `a ≤ j < b` has norm at most `1/L` by `Real.kusmin_landau`. -/
theorem first_difference_bound {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℝ)
    {L : ℝ} (hL : 0 < L)
    (hstep : ∀ i ∈ Icc a b, L ≤ f i - f (i + 1) ∧ f i - f (i + 1) ≤ 1 / 2)
    (hmono : ∀ i ∈ Ico a b, f (i + 1) - f (i + 1 + 1) ≤ f i - f (i + 1)) :
    ‖∑ i ∈ Ico a b, (𝐞 (f i) : ℂ)‖ ≤ 1 / L := by
  rcases hab.eq_or_lt with rfl | hab
  · simpa using (by positivity : (0 : ℝ) ≤ 1 / L)
  let N := b - a - 1
  let g (j : ℕ) := f (b - 1 - j)
  have half : L ≤ 1 / 2 := by
    obtain ⟨hl, hu⟩ := hstep a (mem_Icc.mpr ⟨le_rfl, hab.le⟩)
    exact hl.trans hu
  have step (j : ℕ) (hj : j < N) :
      g (j + 1) - g j = f (b - 1 - (j + 1)) - f (b - 1 - (j + 1) + 1) := by
    unfold g
    rw [show b - 1 - (j + 1) + 1 = b - 1 - j by omega]
  have mono : MonotoneOn (fun j => g (j + 1) - g j) (Set.Iio N) := by
    intro i hi j hj hij
    change j < N at hj
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      refine (ih (by omega)).trans ?_
      dsimp only
      rw [step j (by omega), step (j + 1) hj, ← show b - 1 - (j + 1 + 1) + 1 =
        b - 1 - (j + 1) by omega]
      exact hmono _ (mem_Ico.mpr (by omega))
  have gap (j : ℕ) (hj : j < N) : g (j + 1) - g j ∈ Set.Icc L (1 - L) := by
    rw [step j hj]
    obtain ⟨hl, hu⟩ := hstep (b - 1 - (j + 1)) (mem_Icc.mpr (by omega))
    exact ⟨hl, hu.trans (by linarith)⟩
  have hi := Real.kusmin_landau hL half mono gap
  have he : ∑ i ∈ Ico a b, (𝐞 (f i) : ℂ) =
      ∑ j ∈ range (N + 1), Complex.exp (2 * π * Complex.I * (g j : ℂ)) := by
    have hr := sum_Ico_reflect (fun i => (𝐞 (f i) : ℂ)) 0 (n := b - 1) (m := N + 1) (by omega)
    rw [show b - 1 + 1 - (N + 1) = a by omega, show b - 1 + 1 - 0 = b by omega] at hr
    rw [← hr, Nat.Ico_zero_eq_range]
    refine sum_congr rfl fun j _ => ?_
    rw [Real.fourierChar_apply]
    unfold g
    push_cast
    congr 1
    ring
  rw [he]
  refine hi.trans ?_
  have hs := Real.mul_le_sin (x := π * L / 2) (by positivity) (by nlinarith [Real.pi_pos])
  rw [show 2 / π * (π * L / 2) = L by field_simp] at hs
  rw [Real.cot_eq_cos_div_sin]
  exact div_le_div₀ zero_le_one (Real.cos_le_one _) hL hs

end MathlibExt.NumberTheory.SquarefreeBinomial
