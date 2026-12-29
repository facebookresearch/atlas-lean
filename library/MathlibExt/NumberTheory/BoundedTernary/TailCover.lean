/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BoundedTernary.ChildWidths
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Covering the tail of the child cylinders

For a parent of width `L` and a radius `ρ > 0`, keep the first `⌈√(L/ρ)⌉` children.
A single evenly spaced grid covers all the others.
-/

namespace MathlibExt.NumberTheory.BoundedTernary

open Real Finset

/-- A real number of absolute value at most a natural number `m` has floor in
the integer interval `[-m,m]`. -/
public theorem floor_mem_box {x : ℝ} {m : ℕ} (h : |x| ≤ m) :
    ⌊x⌋ ∈ Icc (-(m : ℤ)) m := by
  rw [mem_Icc, Int.le_floor, Int.cast_neg, Int.cast_natCast]
  exact ⟨(abs_le.mp h).1, by exact_mod_cast (Int.floor_le x).trans (abs_le.mp h).2⟩

private lemma grid (a : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (m : ℕ) :
    ∃ S : Finset ℝ, S.card ≤ 2 * m + 1 ∧ ∀ x : ℝ, |x - a| ≤ m * ρ →
      ∃ y ∈ S, |x - y| ≤ ρ := by
  let t := Icc (-(m : ℤ)) m
  refine ⟨t.image (fun j : ℤ => a + j * ρ), card_image_le.trans ?_, fun x hx => ?_⟩
  · rw [Int.card_Icc]
    omega
  · have h : |(x - a) / ρ| ≤ m := by
      rw [abs_div, abs_of_pos hρ, div_le_iff₀ hρ]
      exact hx
    refine ⟨_, mem_image_of_mem _ (floor_mem_box h), ?_⟩
    have h₁ := (le_div_iff₀ hρ).mp (Int.floor_le ((x - a) / ρ))
    have h₂ := (div_lt_iff₀ hρ).mp (Int.lt_floor_add_one ((x - a) / ρ))
    rw [abs_le]
    constructor <;> linarith

namespace Cylinder

/-- For `ρ > 0` and a positive integer `m` with `L/ρ ≤ m²`, where `L` is the
parent width, at most `8m + 1` closed balls of radius `ρ` cover every child
with index at least `m`. -/
public theorem tail_cover (M : Cylinder) {ρ : ℝ} (hρ : 0 < ρ) {m : ℕ}
    (hm : 0 < m) (hl : M.width / ρ ≤ (m : ℝ) ^ 2) :
    ∃ S : Finset ℝ, S.card ≤ 8 * m + 1 ∧ ∀ k : ℕ, m ≤ k →
      ∀ x : ℝ, (M.child k).Contains x → ∃ y ∈ S, |x - y| ≤ ρ := by
  obtain ⟨S, hs, hx⟩ := grid M.center hρ (4 * m)
  refine ⟨S, by omega, fun k hk x h => hx _ ((M.child_dist k h).trans ?_)⟩
  push_cast
  rw [div_le_iff₀ (by positivity : 0 < (k : ℝ) + 1)]
  have h' : (m : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith [(div_le_iff₀ hρ).mp hl, mul_le_mul_of_nonneg_left h'
    (by positivity : 0 ≤ (m : ℝ) * ρ), mul_pos (Nat.cast_pos.mpr hm) hρ]

end Cylinder
end MathlibExt.NumberTheory.BoundedTernary
