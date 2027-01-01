/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Combinatorics.SetFamily.LYM
import MathlibExt.Combinatorics.LittlewoodOfford
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting sign choices in a short interval

For each subset, record the positions where its contribution to `c - 2 ∑ aᵢ` is larger:
selected negative terms and unselected positive terms. Strict inclusion of these sets
raises the sum by at least the width of a half-open slice, so the slice is an antichain.
-/

open Finset

namespace MathlibExt.GraphTheory.AntipodalGrid

@[expose] public noncomputable section

variable {h t : ℕ}

private theorem slice (A : Finset (Finset (Fin h))) (w : Fin h → ℝ) (b r : ℝ)
    (hw : ∀ i, r ≤ w i) (hr : 0 ≤ r)
    (ha : ∀ s ∈ A, b ≤ ∑ i ∈ s, w i ∧ ∑ i ∈ s, w i < b + r) :
    A.card ≤ h.choose (h / 2) := by
  have ht : IsAntichain (· ⊆ ·) (A : Set (Finset (Fin h))) := by
    intro s hs u hu hne hsu
    obtain ⟨i, hi⟩ := sdiff_nonempty.mpr (fun hus => hne (Subset.antisymm hsu hus))
    have hle := single_le_sum (f := w) (fun j _ => hr.trans (hw j)) hi
    have hsum := Finset.sum_sdiff hsu (f := w)
    linarith [(ha s hs).1, (ha u hu).2, hw i]
  simpa using ht.sperner

private theorem signed_slice (a : Fin h → ℝ) (c b r : ℝ) (hr : 0 < r) (ha : ∀ i, r ≤ |a i|) :
    (univ.filter fun s : Finset (Fin h) => b ≤ c - 2 * (∑ i ∈ s, a i) ∧
      c - 2 * (∑ i ∈ s, a i) < b + r).card ≤ h.choose (h / 2) := by
  let f (s : Finset (Fin h)) := univ.filter fun i => (i ∈ s ↔ a i < 0)
  let base := c - ∑ i, if 0 ≤ a i then 2 * a i else 0
  have he (s : Finset (Fin h)) : c - 2 * (∑ i ∈ s, a i) = base + ∑ i ∈ f s, 2 * |a i| := by
    have hs : (∑ i ∈ s, a i) = ∑ i, if i ∈ s then a i else 0 := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    unfold base f
    rw [hs, sum_filter, mul_sum, show ∀ a b c : ℝ, a - b + c = a - (b - c) by intros; ring,
      ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    by_cases h : a i < 0
    · by_cases hi : i ∈ s <;> simp [hi, h, h.not_ge, abs_of_neg h]
    · by_cases hi : i ∈ s <;> simp [hi, h, le_of_not_gt h, abs_of_nonneg (le_of_not_gt h)]
  have hinj : Function.Injective f := by
    intro s u hsu
    ext i
    have hi := Finset.ext_iff.mp hsu i
    by_cases h : a i < 0
    · simpa [f, h] using hi
    · exact not_iff_not.mp (by simpa [f, h] using hi)
  let F := univ.filter fun s : Finset (Fin h) =>
    b - base ≤ ∑ i ∈ s, 2 * |a i| ∧ ∑ i ∈ s, 2 * |a i| < b - base + r
  apply le_trans (card_le_card_of_injOn (t := F) f _ hinj.injOn)
  · exact slice _ (fun i => 2 * |a i|) (b - base) r (fun i => by linarith [ha i]) hr.le
      (fun _ hi => (mem_filter.mp hi).2)
  · intro s hs
    have h := (mem_filter.mp hs).2
    rw [he] at h
    exact mem_filter.mpr ⟨mem_univ _, by constructor <;> linarith⟩

/-- For `t > 0` and `h ≥ t⁴`, let `h` real coefficients have magnitude at least `r > 0`.
For any real offset `c`, at most a fraction `3/t` of the subsets have twice their sum
within `rt` of `c`, including both endpoints. -/
theorem few_signs (ht : 0 < t) (hh : t ^ 4 ≤ h) (a : Fin h → ℝ) (c r : ℝ)
    (hr : 0 < r) (ha : ∀ i, r ≤ |a i|) :
    t * (univ.filter fun s : Finset (Fin h) => |c - 2 * (∑ i ∈ s, a i)| ≤ r * t).card ≤
      3 * 2 ^ h := by
  let F := fun k : ℕ => univ.filter fun s : Finset (Fin h) =>
    (k : ℝ) * r - r * t ≤ c - 2 * (∑ i ∈ s, a i) ∧
      c - 2 * (∑ i ∈ s, a i) < (k : ℝ) * r - r * t + r
  have hcover : (univ.filter fun s : Finset (Fin h) => |c - 2 * (∑ i ∈ s, a i)| ≤ r * t) ⊆
      (range (2 * t + 1)).biUnion F := by
    intro s hs
    let x := c - 2 * (∑ i ∈ s, a i)
    have hs' : |x| ≤ r * t := (mem_filter.mp hs).2
    let k := ⌊(x + r * t) / r⌋₊
    have h₀ : 0 ≤ x + r * t := by linarith [(abs_le.mp hs').1]
    have hlo : (k : ℝ) * r ≤ x + r * t := (le_div_iff₀ hr).mp
      (Nat.floor_le (div_nonneg h₀ hr.le))
    have hhi : x + r * t < ((k : ℝ) + 1) * r :=
      (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)
    have hk : k ≤ 2 * t := by
      have hk' : (k : ℝ) ≤ 2 * t := by
        apply le_of_mul_le_mul_right _ hr
        linarith [(abs_le.mp hs').2]
      exact_mod_cast hk'
    refine mem_biUnion.mpr ⟨k, mem_range.mpr (by omega), mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    change (k : ℝ) * r - r * t ≤ x ∧ x < (k : ℝ) * r - r * t + r
    constructor <;> linarith
  have hcount : ((range (2 * t + 1)).biUnion F).card ≤ (2 * t + 1) * h.choose (h / 2) := by
    apply card_biUnion_le.trans
    have hle (k : ℕ) : (F k).card ≤ h.choose (h / 2) := signed_slice a c _ r hr ha
    simpa using sum_le_sum (s := range (2 * t + 1)) (fun k _ => hle k)
  have hc : t ^ 2 * h.choose (h / 2) ≤ 2 ^ h := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    rw [mul_pow, ← pow_mul, pow_right_comm 2 h 2]
    exact (Nat.mul_le_mul_right _ hh).trans
      (MathlibExt.Combinatorics.ScottishBook179Wanted.mul_choose_half_sq_le_four_pow h)
  calc
    _ ≤ t * ((2 * t + 1) * h.choose (h / 2)) :=
      Nat.mul_le_mul_left _ ((card_le_card hcover).trans hcount)
    _ ≤ t * ((3 * t) * h.choose (h / 2)) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (by omega))
    _ = 3 * (t ^ 2 * h.choose (h / 2)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hc

end

end MathlibExt.GraphTheory.AntipodalGrid
