/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZetaTwelfthMoment.ShiftSum
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Correlation rows on a grid

Differences of indices in a fixed row give distinct signed integers. The zero shift
uses this spacing, and the other shifts need only the diameter of the set of heights.
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMoment

open Finset Real
open scoped SchwartzMap

/-- Heights on a grid of spacing `G` starting at `y`. -/
@[expose] public def height (y G : ℝ) (i : ℕ) : ℝ := y + i * G

/-- On a grid starting at `y` with spacing `G > 0`, the distance between heights `i`
and `j` is `G` times the absolute difference of their indices. -/
public lemma height_distance (y : ℝ) {G : ℝ} (hG : 0 < G) (i j : ℕ) :
    |height y G j - height y G i| = |(((j : ℤ) - i : ℤ) : ℝ)| * G := by
  push_cast
  rw [height, height, add_sub_add_left_eq_sub, ← sub_mul, abs_mul, abs_of_pos hG]

/-- **Reciprocal distances in one grid row.** For indices `S ⊆ {0,…,N}` on a grid with
spacing `G > 0`, the sum of reciprocal distances from the height at `i ∈ S` to the other
heights is at most `2 (1 + log N) / G`. -/
public lemma row_inv {N : ℕ} (S : Finset ℕ) (hS : ∀ j ∈ S, j ≤ N) {i : ℕ} (hi : i ∈ S)
    (y : ℝ) {G : ℝ} (hG : 0 < G) :
    ∑ j ∈ S.erase i, 1 / |height y G j - height y G i| ≤ 2 * (1 + log N) / G := by
  simp_rw [height_distance y hG i, ← div_div]
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ hG.le
  calc
    _ ≤ ∑ m ∈ modes N, 1 / |(m : ℝ)| := by
      apply sum_le_sum_of_injOn (fun j : ℕ ↦ (j : ℤ) - i)
      · intro a _ b _ hab
        exact_mod_cast (sub_left_inj.mp hab)
      · intro m hm
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hm
        have hj' := mem_erase.mp hj
        have hjN := hS j hj'.2
        have hiN := hS i hi
        rw [mem_modes]
        omega
      · exact fun _ _ ↦ le_rfl
      · exact fun _ _ _ ↦ by positivity
    _ ≤ _ := by
      rw [sum_modes, two_mul]
      have h : ∑ j ∈ Icc 1 N, (j : ℝ)⁻¹ ≤ 1 + log N := by
        simpa [harmonic_eq_sum_Icc] using harmonic_le_one_add_log N
      simpa [one_div] using add_le_add h h

/-- **Correlation row bound.** For each Schwartz function `A` there exists `C > 0` with the
following property. Let `T > 0`, `X ≥ 1`, `0 < G ≤ 2X`, `i ∈ S ⊆ {0,…,N}` and `y + iG ≥ T/2`.
Suppose each height `y + jG` for `j ∈ S` lies within `D` of `y + iG` and `L` dominates `1`,
`1 + log N` and `1 + log (3X)`. The sum of the norms of the correlations between `y + iG`
and `y + jG` over `j ∈ S` and integer shifts `|n| ≤ 3X`, including zero, is at most
`C (L/G + #S (XL + √(XD))/T)`. -/
public theorem correlation_row (A : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T X G D L y : ℝ) (N : ℕ) (S : Finset ℕ) (i : ℕ),
      0 < T → 1 ≤ X → 0 < G → G ≤ 2 * X → 1 ≤ L → 1 + log N ≤ L → 1 + log (3 * X) ≤ L →
      (∀ j ∈ S, j ≤ N) → i ∈ S → T / 2 ≤ height y G i →
      (∀ j ∈ S, |height y G j - height y G i| ≤ D) →
      ∑ j ∈ S, ∑ n ∈ insert (0 : ℤ) (modes ⌊3 * X⌋₊),
        ‖correlation A X G (height y G i) (height y G j) n‖ ≤
        C * (L / G + S.card * ((X * L + √(X * D)) / T)) := by
  obtain ⟨B, hB, hb⟩ := correlation_bounds A
  obtain ⟨C, hC, hc⟩ := sum_correlation_le A
  refine ⟨4 * B + C, by positivity, ?_⟩
  intro T X G D L y N S i hT hX hG hg hL hN hlog hS hi ht hD
  have hx := zero_lt_one.trans_le hX
  have hL0 := zero_lt_one.trans_le hL
  have hg' : G / X ∈ Set.Icc (0 : ℝ) 2 := ⟨by positivity, (div_le_iff₀ hx).mpr hg⟩
  let F := fun (j : ℕ) (n : ℤ) ↦ ‖correlation A X G (height y G i) (height y G j) n‖
  have hzero : ∑ j ∈ S, F j 0 ≤ 4 * B * (L / G) := by
    rw [← sum_erase_add _ _ hi]
    have hii : F i 0 ≤ 2 * B * (L / G) := by
      simp only [F, Int.cast_zero]
      refine (hb T X G _ (height y G i) 0 hT ht hX hg').1.trans ?_
      rw [← mul_div_assoc, div_le_div_iff₀ hx hG]
      calc
        _ ≤ B * (2 * X) := by gcongr
        _ = 2 * B * 1 * X := by ring
        _ ≤ _ := by gcongr
    have hoff : ∑ j ∈ S.erase i, F j 0 ≤ 2 * B * (L / G) := by
      calc
        _ ≤ ∑ j ∈ S.erase i, B * (1 / |height y G j - height y G i|) := by
          apply sum_le_sum
          intro j hj
          have hne : height y G j ≠ height y G i := by
            simp only [height, ne_eq, add_right_inj, mul_left_inj' hG.ne', Nat.cast_inj]
            exact (mem_erase.mp hj).1
          simp only [F, Int.cast_zero, mul_one_div]
          exact (hb T X G _ _ 0 hT ht hX hg').2.1 rfl hne
        _ ≤ _ := by
          rw [← mul_sum]
          refine (mul_le_mul_of_nonneg_left (row_inv S hS hi y hG) hB.le).trans ?_
          rw [show 2 * B * (L / G) = B * (2 * L / G) by ring]
          gcongr
    linarith
  have hnonzero : ∑ j ∈ S, ∑ n ∈ modes ⌊3 * X⌋₊, F j n ≤
      S.card * (C * (X * L + √(X * D)) / T) := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro j hj
    refine (hc T X G _ _ D hT ht hX hg' (hD j hj)).trans ?_
    gcongr
  have hn : (0 : ℤ) ∉ modes ⌊3 * X⌋₊ := by simp [mem_modes]
  change ∑ j ∈ S, ∑ n ∈ insert (0 : ℤ) (modes ⌊3 * X⌋₊), F j n ≤ _
  simp_rw [sum_insert hn, sum_add_distrib]
  refine (add_le_add hzero hnonzero).trans ?_
  have hnn : 0 ≤ 4 * B * S.card * ((X * L + √(X * D)) / T) + C * (L / G) := by positivity
  exact sub_nonneg.mp (le_trans hnn (le_of_eq (by ring)))

end MetaMathlibExt.ZetaTwelfthMoment
