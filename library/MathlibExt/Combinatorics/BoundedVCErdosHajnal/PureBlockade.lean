/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.BoundedVCErdosHajnal.VCBlockade
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pure blockades at a real-valued accuracy

Rounding the reciprocal accuracy to an integer preserves polynomial width and the maximum
fraction of exceptional neighbors in every pair of blocks.
-/

namespace MathlibExt.Combinatorics.PureBlocks

open Finset

/-- For every neighborhood VC bound `d` there is an integer `b ≥ 2` such that for
`0 < ε < 1/2`, every symmetric Boolean relation on `n ≥ ε⁻ᵇ` points of VC-dimension at most `d`
admits `⌈1/ε⌉` disjoint blocks of a common size between `εᵇ n` and `ε² n`. For each distinct
pair of blocks one color has at most an `ε` fraction of exceptions at each vertex, toward
the opposite block in either direction.

Source: [T. Nguyen, A. Scott and P. Seymour, *Induced subgraph density. VI. Bounded VC-dimension*
(Theorem 2.4)][nguyenScottSeymour2025boundedVC]. -/
public theorem pure_blockade (d : ℕ) : ∃ b : ℕ, 2 ≤ b ∧
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (R : V → V → Bool),
    (∀ x y, R x y = R y x) → (univ.image (row R)).vcDim ≤ d →
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ε⁻¹ ^ b ≤ Fintype.card V →
    ∃ (B : Fin ⌈ε⁻¹⌉₊ → Finset V) (u : ℕ), ε ^ b * Fintype.card V ≤ u ∧
      (u : ℝ) ≤ ε ^ 2 * Fintype.card V ∧ (∀ i, (B i).card = u) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧ ∀ i j, i ≠ j → ∃ c : Bool,
        (∀ x ∈ B i, (((B j).filter fun y => R x y ≠ c).card : ℝ) ≤ ε * u) ∧
        ∀ y ∈ B j, (((B i).filter fun x => R y x ≠ c).card : ℝ) ≤ ε * u := by
  let a := labelExponent d + 7
  refine ⟨2 * a, by dsimp [a]; omega, ?_⟩
  intro V _ _ R hsym hd ε hε hhalf hn
  let k := ⌈ε⁻¹⌉₊
  have h₂ : 2 ≤ ε⁻¹ := (le_inv_comm₀ (by norm_num) hε).mpr (by linarith)
  have hk₁ : ε⁻¹ ≤ (k : ℝ) := Nat.le_ceil _
  have hk : 2 ≤ k := by exact_mod_cast h₂.trans hk₁
  have hk₂ : (k : ℝ) ≤ ε⁻¹ ^ 2 := by
    have lt := Nat.ceil_lt_add_one (inv_nonneg.mpr hε.le)
    change (k : ℝ) < ε⁻¹ + 1 at lt
    nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (inv_nonneg.mpr hε.le)]
  have kp : (k : ℝ) ^ a ≤ ε⁻¹ ^ (2 * a) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hk₂ _
  have kn : k ^ a ≤ Fintype.card V := by exact_mod_cast kp.trans hn
  obtain ⟨B, u, low, high, hu, dis, pur⟩ := blockade_of_vcDim R hsym hd hk kn
  have low' : (Fintype.card V : ℝ) ≤ u * (k : ℝ) ^ a := by exact_mod_cast low
  have high' : (k : ℝ) ^ 2 * u ≤ Fintype.card V := by exact_mod_cast high
  have ep : 1 ≤ ε * (k : ℝ) := by simpa [mul_comm] using (inv_le_iff_one_le_mul₀ hε).mp hk₁
  have rowLe (v : ℕ) (hv : k * v ≤ u) : (v : ℝ) ≤ ε * u := by
    have hv' : (k : ℝ) * v ≤ u := by exact_mod_cast hv
    calc
      _ ≤ (ε * k) * v := by simpa using mul_le_mul_of_nonneg_right ep (Nat.cast_nonneg v)
      _ = ε * (k * v) := mul_assoc ..
      _ ≤ _ := mul_le_mul_of_nonneg_left hv' hε.le
  refine ⟨B, u, ?_, ?_, hu, dis, fun i j ne => ?_⟩
  · have hl := low'.trans (mul_le_mul_of_nonneg_left kp (Nat.cast_nonneg u))
    rw [inv_pow, ← div_eq_mul_inv] at hl
    simpa [mul_comm] using (le_div_iff₀ (pow_pos hε _)).mp hl
  · have hu' := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr hε.le) hk₁ 2)
      (Nat.cast_nonneg u)).trans high'
    rw [inv_pow, ← div_eq_inv_mul] at hu'
    simpa [mul_comm] using (div_le_iff₀ (pow_pos hε _)).mp hu'
  · obtain ⟨c, hi, hj⟩ := pur i j ne
    exact ⟨c, fun x hx => rowLe _ (by rw [← hu j]; exact hi x hx),
      fun y hy => rowLe _ (by rw [← hu i]; exact hj y hy)⟩

end MathlibExt.Combinatorics.PureBlocks
