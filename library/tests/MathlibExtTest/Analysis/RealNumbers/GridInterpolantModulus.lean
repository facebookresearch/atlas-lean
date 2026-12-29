/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.RealNumbers.GridInterpolantModulus
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Pasting at zero and increments of interpolated samples -/

open Real Set AffineMap

namespace GridInterpolantModulusTest

-- Jiří Lebl, Basic Analysis I, v6.3, §3.2, Exercise 3.2.14, p. 128, https://www.jirka.org/ra/.
-- Values outside the respective closed intervals are unrestricted and are never used there.
example (f g : ℝ → ℝ) (hf : ContinuousOn f (Icc (-1) 0)) (hg : ContinuousOn g (Icc 0 1))
    (h₀ : f 0 = g 0) : ContinuousOn (fun x ↦ if x ≤ 0 then f x else g x) (Icc (-1) 1) := by
  let p (x : ℝ) := if x ≤ 0 then f x else g x
  have h₁ : ContinuousOn p (Icc (-1) 0) := hf.congr (fun x hx ↦ by simp [p, hx.2])
  have h₂ : ContinuousOn p (Icc 0 1) := hg.congr (fun x hx ↦ by
    rcases hx.1.eq_or_lt with rfl | h
    · simpa [p] using h₀
    · simp [p, not_le.mpr h])
  rw [← Icc_union_Icc_eq_Icc (b := (0 : ℝ)) (by norm_num) (by norm_num)]
  exact h₁.union_of_isClosed h₂ isClosed_Icc isClosed_Icc

-- Interpolating an unbounded sequence of squares still gives a continuous function at each knot.
example : Continuous (gridInterpolant (fun j : ℤ ↦ (j : ℝ)^2)) := continuous_gridInterpolant _

private def samples (j : ℤ) : ℝ := if j ≤ 0 then 0 else if j = 1 then 2 else 5

private lemma half_cell (j : ℤ) : gridInterpolant samples ((j : ℝ) + 3/2) =
    (samples (j+1) + samples (j+2))/2 := by
  have h : ⌊(j : ℝ) + 3/2⌋ = j + 1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
  rw [gridInterpolant, h, Int.fract, h, lineMap_apply_ring]
  push_cast; rw [show j+1+1 = j+2 by omega]; ring

private lemma start_bound (j : ℤ) :
    |gridInterpolant samples ((j : ℝ) + 3/2) - gridInterpolant samples j| ≤ 7/2 := by
  rw [half_cell]
  simp only [gridInterpolant, Int.floor_intCast, Int.fract_intCast, lineMap_apply_zero]
  simp only [samples]; split_ifs <;> norm_num <;> omega

-- Checking only the unshifted knots misses the worst increment. At lag 3/2 all integer
-- starts give at most 7/2, but starting at 1/2 and ending at 2 gives 4.
example : (∀ j : ℤ, |gridInterpolant samples ((j : ℝ) + 3/2) - gridInterpolant samples j| ≤ 7/2) ∧
    ¬ (∀ x : ℝ, |gridInterpolant samples (x + 3/2) - gridInterpolant samples x| ≤ 7/2) := by
  refine ⟨start_bound, fun h ↦ ?_⟩
  have H := h (1/2)
  norm_num [gridInterpolant, Int.fract, lineMap_apply_ring, samples] at H

-- Both sets of knots, on the other hand, suffice for the exact bound 4.
example : ∀ x : ℝ, |gridInterpolant samples (x + 3/2) - gridInterpolant samples x| ≤ 4 := by
  apply (gridInterpolant_shift_bound_iff samples (3/2) 4).mpr
  rintro x ⟨j,rfl | h⟩
  · exact (start_bound j).trans (by norm_num)
  · have e : x = ((j-3 : ℤ) : ℝ) + 3/2 := by push_cast; linarith
    rw [h, e, half_cell]
    simp only [gridInterpolant, Int.floor_intCast, Int.fract_intCast, lineMap_apply_zero]
    simp only [samples]; split_ifs <;> norm_num <;> omega

-- An integer endpoint forces every proposed uniform bound to be at least four.
example {M : ℝ} (h : ∀ x : ℝ,
    |gridInterpolant samples (x + 3/2) - gridInterpolant samples x| ≤ M) : 4 ≤ M := by
  have h₂ := (gridInterpolant_shift_bound_iff samples (3/2) M).mp h (1/2)
    ⟨2, Or.inr (by norm_num)⟩
  norm_num [gridInterpolant, Int.fract, lineMap_apply_ring, samples] at h₂
  exact h₂

-- The discrete modulus ceil(n/2) is subadditive and increasing but its slopes alternate
-- between one and zero, so it has no concavity assumption to exploit.
private def w (n : ℕ) : ℝ := ((n+1)/2 : ℕ)
private lemma mono_w : Monotone w := fun i j hij ↦ by
  change (((i+1)/2 : ℕ) : ℝ) ≤ (((j+1)/2 : ℕ) : ℝ)
  exact_mod_cast Nat.div_le_div_right (by omega : i+1 ≤ j+1)
private lemma sub_w (i j : ℕ) : w (i+j) ≤ w i + w j := by
  change (((i+j+1)/2 : ℕ) : ℝ) ≤ (((i+1)/2 : ℕ) : ℝ) + (((j+1)/2 : ℕ) : ℝ)
  exact_mod_cast (show (i+j+1)/2 ≤ (i+1)/2 + (j+1)/2 by omega)

example : IsGreatest {v : ℝ | ∃ a : ℤ → ℝ, (∀ j : ℤ, ∀ m : ℕ, |a (j+m) - a j| ≤ w m) ∧
    ∃ x : ℝ, v = |gridInterpolant a (x + 5/2) - gridInterpolant a x|} (3/2) := by
  have h := isGreatest_gridInterpolant_shift (w := w) (by norm_num [w]) mono_w sub_w 2
    (u := 1/2) (by norm_num)
  norm_num [w] at h ⊢; exact h

-- Two local lag bounds are enough even without an entire subadditive profile.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℤ → E)
    (h₁ : ∀ j, ‖a (j+1) - a j‖ ≤ 2) (h₂ : ∀ j, a (j+2) = a j) :
    ∀ x : ℝ, ‖gridInterpolant a (x+3/2) - gridInterpolant a x‖ ≤ 1 := by
  have H := norm_gridInterpolant_shift_le a 1 (u := 1/2) (A := 2) (B := 0) (by norm_num)
    (by simpa using h₁) (fun j ↦ by norm_num [h₂ j])
  norm_num at H ⊢; exact H

end GridInterpolantModulusTest
