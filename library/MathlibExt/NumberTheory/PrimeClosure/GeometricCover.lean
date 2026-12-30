/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeClosure.LogDecomposition
import Mathlib.Tactic

/-!
# Covering a product constraint by rectangles

For `N ≥ 1`, `Y ≥ 1` and `R > 1`, use successive powers of `R` to partition the first factor
of a pair of nonunit `Y`-rough numbers into disjoint strips. Freezing the second cutoff at
each left endpoint gives boxes whose upper coordinates have product `R N`. Given a uniform
nonnegative bound on the sum over such boxes with both sides at least `Y`, there is a cover
through `N` with the corresponding sum bound in `cover_by_boxes`.
-/

open Finset Real

namespace MathlibExt.NumberTheory.PrimeClosure

/-- The members of `S` are positive nonunit `Y`-rough numbers at most `P`. -/
@[expose] public def Side (Y P : ℝ) (S : Finset ℕ) : Prop :=
  ∀ x ∈ S, x.IsRough ⌊Y⌋₊ ∧ x ≠ 1 ∧ (x : ℝ) ≤ P

private noncomputable def sideSet (Y P : ℝ) := (rough ⌊P⌋₊ Y).erase 1

private theorem sideSet_spec {Y P : ℝ} (hp : 0 ≤ P) {x : ℕ} :
    x ∈ sideSet Y P ↔ x.IsRough ⌊Y⌋₊ ∧ x ≠ 1 ∧ (x : ℝ) ≤ P := by
  rw [sideSet, mem_erase, mem_rough, Nat.le_floor_iff hp, and_left_comm]

private theorem strip {R Y x : ℝ} (hr : 1 < R) (hy : 1 ≤ Y) (hx : Y < x)
    {k : ℕ} (hk : x ≤ R ^ k) :
    ∃ j < k, Y * R ^ j < x ∧ x ≤ Y * R ^ (j + 1) := by
  have ht : x ≤ Y * R ^ k :=
    hk.trans (le_mul_of_one_le_left (by positivity) hy)
  clear hk
  induction k with
  | zero => simp only [pow_zero, mul_one] at ht; exact (hx.not_ge ht).elim
  | succ k ih =>
    rcases lt_or_ge (Y * R ^ k) x with h | h
    · exact ⟨k, Nat.lt_succ_self _, h, ht⟩
    obtain ⟨i, hi, hf⟩ := ih h
    exact ⟨i, Nat.lt_succ_of_lt hi, hf⟩

/-- For `N ≥ 1`, `Y ≥ 1`, and `R > 1`, a uniform nonnegative bound `E`
on the bilinear sum over all sets of nonunit `Y`-rough numbers on
each side of lengths at least `Y` and product `R N` gives a cover
of products through `N`, extending at most to `⌊R N⌋`, costing at most
`(log N / log R + 1) E`. -/
public theorem cover_by_boxes {N : ℕ} {Y R θ E : ℝ} (hn : 0 < N) (hy : 1 ≤ Y)
    (hr : 1 < R) (he : 0 ≤ E)
    (h : ∀ P M : ℝ, Y ≤ P → Y ≤ M → P * M = R * N →
      ∀ S T, Side Y P S → Side Y M T → ‖pairSum (S ×ˢ T) θ‖ ≤ E) :
    ∃ W, Covers W N ⌊R * N⌋₊ Y ∧ ‖pairSum W θ‖ ≤ (log N / log R + 1) * E := by
  let k := ⌈log N / log R⌉₊
  let a (j : ℕ) := Y * R ^ j
  let b (j : ℕ) := N / a j
  let S (j : ℕ) := (sideSet Y (a (j + 1))).filter (fun x : ℕ => a j < x)
  let T (j : ℕ) := sideSet Y (b j)
  let W (j : ℕ) := S j ×ˢ T j
  have hr₀ : 0 < R := by linarith
  have hy₀ : 0 < Y := by linarith
  have ha (j) : 0 < a j := by unfold a; positivity
  have hb (j) : 0 < b j := div_pos (by positivity) (ha j)
  have hab (j) : a (j + 1) * b j = R * N := by
    unfold b a
    rw [pow_succ]
    field_simp
  have hs (j) : Side Y (a (j + 1)) (S j) := fun _ hx =>
    (sideSet_spec (ha _).le).mp (mem_filter.mp hx).1
  have ht (j) : Side Y (b j) (T j) := fun _ hx => (sideSet_spec (hb _).le).mp hx
  have hw {i j : ℕ} (hij : i < j) : Disjoint (W i) (W j) := by
    refine disjoint_left.mpr fun z hi hj => ?_
    have h₁ := (hs i _ (mem_product.mp hi).1).2.2
    have h₂ := (mem_filter.mp (mem_product.mp hj).1).2
    exact h₂.not_ge (h₁.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hr.le hij) hy₀.le))
  have hd : (range k : Set ℕ).PairwiseDisjoint W := by
    intro i _ j _ hij
    exact (lt_or_gt_of_ne hij).elim (fun h => hw h) (fun h => (hw h).symm)
  have hk : (N : ℝ) ≤ R ^ k := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_pow, ← div_le_iff₀ (log_pos hr)]
    exact Nat.le_ceil _
  refine ⟨(range k).biUnion W, ⟨?_, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨j, _, hz⟩ := mem_biUnion.mp hz
    obtain ⟨hx, hx', hu⟩ := hs j _ (mem_product.mp hz).1
    obtain ⟨hm, hm', hv⟩ := ht j _ (mem_product.mp hz).2
    refine ⟨hx', hm', mem_rough.mpr ⟨hx.mul hm, Nat.le_floor ?_⟩⟩
    rw [Nat.cast_mul, ← hab j]
    exact mul_le_mul hu hv (by positivity) (ha _).le
  · rintro ⟨x, y⟩ hx hy' hxy
    obtain ⟨hf, hn'⟩ := mem_rough.mp hxy
    obtain ⟨h₁, h₂⟩ := Nat.isRough_mul.mp hf
    have hu : (x : ℝ) * y ≤ N := by exact_mod_cast hn'
    have hv : (x : ℝ) ≤ N := by exact_mod_cast (Nat.le_mul_of_pos_right x h₂.pos).trans hn'
    obtain ⟨j, hj, hl, hu'⟩ := strip hr hy (rough_lt h₁ hx) (hv.trans hk)
    refine mem_biUnion.mpr ⟨j, mem_range.mpr hj, mem_product.mpr ⟨mem_filter.mpr
      ⟨(sideSet_spec (ha _).le).mpr ⟨h₁, hx, hu'⟩, hl⟩, (sideSet_spec (hb j).le).mpr
      ⟨h₂, hy', (le_div_iff₀ (ha j)).mpr ?_⟩⟩⟩
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hl.le (by positivity)).trans hu
  · have hw' (j) : ‖pairSum (W j) θ‖ ≤ E := by
      by_cases h₀ : Y ≤ b j
      · exact h _ _ (le_mul_of_one_le_right hy₀.le (one_le_pow₀ hr.le)) h₀
          (hab j) _ _ (hs j) (ht j)
      have hem : T j = ∅ := eq_empty_iff_forall_notMem.mpr fun y hmem => by
        obtain ⟨h₁, h₂, h₃⟩ := ht j y hmem
        exact h₀ ((rough_lt h₁ h₂).le.trans h₃)
      simpa [W, hem, pairSum] using he
    unfold pairSum
    rw [sum_biUnion hd]
    refine (norm_sum_le ..).trans ((sum_le_sum (fun j _ => hw' j)).trans ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one
      (div_nonneg (log_nonneg (by exact_mod_cast hn)) (log_pos hr).le)).le he

end MathlibExt.NumberTheory.PrimeClosure
