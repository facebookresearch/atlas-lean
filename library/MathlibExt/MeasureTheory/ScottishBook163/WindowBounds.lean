/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.ScottishBook163.Candidates
public import MathlibExt.MeasureTheory.ScottishBook163.DescentBounds

/-!
# Window sizes in the finite-stage induction

A family of total weight at most `32` with each weight at least `(1 / 2) ^ q` has at most
`2 ^ (q + 5)` members. If `s` is at most this bound and there are at most
`2 ^ (q + 5) * baseBudget (q - 1)` protected coordinates, the thin-mark cardinality bound
supplies enough endpoints for `2 ^ (q + 7)` windows per row. If `s` windows together contain
at least half of a nonempty index set, one contains at least a `1 / 2 ^ (q + 6)` fraction.

## References

* [M. Talagrand, *Maharam's problem* (§5, (5.4)–(5.8))][talagrand2006maharam]
-/

@[expose] public section

open Finset
open scoped NNReal

namespace MathlibExt.MeasureTheory.Talagrand

/-- A count of marks each costing at least the layer's dyadic weight. -/
theorem card_le_cap {η : Type*} (F : Finset η) (w : η → ℝ≥0) (q : ℕ)
    (ht : ∑ j ∈ F, w j ≤ 32) (hl : ∀ j ∈ F, (1 / 2 : ℝ≥0) ^ q ≤ w j) :
    F.card ≤ 2 ^ (q + 5) := by
  have h1 : (F.card : ℝ≥0) / 2 ^ q ≤ 32 := calc
    _ = ∑ _j ∈ F, (1 / 2 : ℝ≥0) ^ q := by simp [nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ _ := (sum_le_sum hl).trans ht
  rw [div_le_iff₀ (by positivity)] at h1
  have h2 : (F.card : ℝ≥0) ≤ 2 ^ (q + 5) := by
    rw [pow_add, show (2 : ℝ≥0)^5 = 32 by norm_num, mul_comm]; exact h1
  exact_mod_cast h2

/-- The number of endpoints required by the candidate-window construction is within the
coordinate bound for every new mark in a cheap cover. -/
theorem enough_endpoints {q s b : ℕ} (hs : s ≤ 2 ^ (q + 5))
    (hb : b ≤ 2 ^ (q + 5) * baseBudget (q - 1)) :
    s * (2 ^ (q + 7) + b + 1) ≤ 2 ^ (2 * q + 10) * (8 + baseBudget (q - 1)) := by
  let c := 2 ^ (q + 5)
  have hc : 0 < c := by dsimp [c]; positivity
  have h4 : 2 ^ (q + 7) = 4 * c := by
    dsimp [c]; rw [show q + 7 = (q + 5) + 2 by omega, pow_add]; ring
  have hc2 : 2 ^ (2 * q + 10) = c * c := by
    dsimp [c]; rw [show 2*q+10 = (q+5)+(q+5) by omega, pow_add]
  change s ≤ c at hs
  change b ≤ c * _ at hb
  rw [h4, hc2]
  calc s * (4*c+b+1) ≤ c * (4*c+(c*baseBudget (q-1))+1) := by gcongr
       _ ≤ c * (8*c+c*baseBudget (q-1)) := Nat.mul_le_mul_left _ (by omega)
       _ = _ := by ring

/-- Whenever the selected windows contain at least half of a mark's indices, at least one
selected window contains a `2^(-q-6)` fraction. -/
theorem exists_heavy_row {s q : ℕ} (W : Fin s → Finset ℕ) (I : Finset ℕ) (hne : I.Nonempty)
    (hs : s ≤ 2 ^ (q + 5)) (hheavy : I.card ≤ 2 * (I ∩ univ.biUnion W).card) :
    ∃ i, I.card ≤ 2 ^ (q + 6) * (I ∩ W i).card := by
  rcases Nat.eq_zero_or_pos s with rfl | hspos
  · have he : (univ : Finset (Fin 0)) = ∅ := by simp
    rw [he] at hheavy
    have hz : I.card = 0 := by simpa using hheavy
    exact ((card_pos.mpr hne).ne' hz).elim
  obtain ⟨i, _, hm⟩ := univ.exists_max_image (fun j ↦ (I ∩ W j).card)
    (show (univ : Finset (Fin s)).Nonempty from ⟨⟨0, hspos⟩, mem_univ _⟩)
  have hc : (I ∩ univ.biUnion W).card ≤ s * (I ∩ W i).card := calc
    _ ≤ ∑ j, (I ∩ W j).card := by rw [inter_biUnion]; exact card_biUnion_le
    _ ≤ ∑ _j : Fin s, (I ∩ W i).card := sum_le_sum (fun j _ ↦ hm j (mem_univ _))
    _ = _ := by simp
  refine ⟨i, (hheavy.trans (Nat.mul_le_mul_left _ hc)).trans ?_⟩
  rw [← Nat.mul_assoc, show q + 6 = (q + 5) + 1 by omega, pow_succ, mul_comm _ 2]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)

end MathlibExt.MeasureTheory.Talagrand
