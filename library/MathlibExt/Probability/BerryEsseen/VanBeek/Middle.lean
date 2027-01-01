/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BerryEsseen.VanBeek.CellBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Summing the cell bounds in the middle range

Put each interior point of the grid of order `N > 0` in its half-open
frequency column. Each column then has at most `N/100 + 1` points.
For `1/10 ≤ δ ≤ 7/10`, the checked row bound therefore gives an
envelope sum at most `0.9 N + 90`. The upper ratio endpoint belongs
to the last row.
-/

public section

namespace BerryEsseen.VanBeek

private theorem choose_row {δ : ℝ} (hl : 1 / 10 ≤ δ) (hu : δ ≤ 7 / 10) :
    ∃ d : ℕ, 10 ≤ d ∧ d < 70 ∧ hundredth d ≤ δ ∧ δ ≤ hundredth (d + 1) := by
  have hp : 0 ≤ 100 * δ := by linarith
  let d := ⌊100 * δ⌋₊
  have hd : (d : ℝ) ≤ 100 * δ := Nat.floor_le hp
  have hd' : 100 * δ < (d : ℝ) + 1 := Nat.lt_floor_add_one _
  rcases lt_or_ge d 70 with h | h
  · have h₀ : 10 ≤ d := Nat.le_floor (by norm_num; linarith)
    refine ⟨d, h₀, h, ?_, ?_⟩ <;>
      unfold hundredth <;> push_cast <;> linarith
  have h₀ : (70 : ℝ) ≤ d := by exact_mod_cast h
  exact ⟨69, by decide, by decide, by norm_num [hundredth]; linarith,
    by norm_num [hundredth]; linarith⟩

private theorem column_edges {N i k : ℕ} (hn : 0 < N) (he : 100 * k / N = i) :
    i * N ≤ 100 * k ∧ 100 * k < i * N + N := by
  subst i
  refine ⟨Nat.div_mul_le_self _ _, ?_⟩
  rw [← Nat.succ_mul]
  exact (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self _)

private theorem column_count {N : ℕ} (hn : 0 < N) (i : ℕ) :
    ((Finset.Ico 1 N).filter fun k => 100 * k / N = i).card ≤ N / 100 + 1 := by
  let a := (i * N + 99) / 100
  refine le_trans (Finset.card_le_card (t := Finset.Icc a (a + N / 100)) ?_) ?_
  · intro k hk
    have he := column_edges hn (Finset.mem_filter.mp hk).2
    rw [Finset.mem_Icc]
    unfold a
    omega
  rw [Nat.card_Icc]
  omega

private theorem column_total {N d i : ℕ} {δ : ℝ} (hn : 0 < N) (hd : 10 ≤ d) (hd' : d < 70)
    (hl : hundredth d ≤ δ) (hu : δ ≤ hundredth (d + 1)) (hi : i < 100) :
    (∑ k ∈ Finset.Ico 1 N with 100 * k / N = i, envelope δ (k / (N : ℝ))) ≤
      (N / 100 + 1 : ℝ) * (cell d i / (1000000 : ℝ)) := by
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
  refine (Finset.sum_le_card_nsmul _ _ (cell d i / (1000000 : ℝ)) ?_).trans ?_
  · intro k hk
    obtain ⟨hk, he⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk₀, hk₁⟩ := Finset.mem_Ico.mp hk
    have hk' : 0 < k := hk₀
    obtain ⟨he₀, he₁⟩ := column_edges hn he
    have h₀ : (i : ℝ) * N ≤ 100 * k := by exact_mod_cast he₀
    have h₁ : (100 : ℝ) * k < i * (N : ℝ) + N := by exact_mod_cast he₁
    refine envelope_le_cell hd hd' hi hl hu (by positivity)
      ((div_lt_one hn').mpr (by exact_mod_cast hk₁)) ?_ ?_
    · rw [hundredth, div_le_div_iff₀ (by norm_num) hn']
      linarith
    rw [hundredth, Nat.cast_add, Nat.cast_one, div_le_div_iff₀ hn' (by norm_num)]
    linarith
  rw [nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine le_trans (Nat.cast_le.mpr (column_count hn i)) ?_
  rw [Nat.cast_add, Nat.cast_one]
  exact add_le_add_left (by simpa using (Nat.cast_div_le (α := ℝ) (m := N) (n := 100))) _

/-- For every ratio in the closed interval `[1/10,7/10]` the grid
bound holds. The proof sums the column bounds by
`Finset.sum_fiberwise_of_maps_to` and uses `row_sum_lt`. -/
theorem grid_middle {δ : ℝ} (hl : 1 / 10 ≤ δ) (hu : δ ≤ 7 / 10) : GridBound δ := by
  obtain ⟨d, hd, hd', hl', hu'⟩ := choose_row hl hu
  refine ⟨90, fun N hn => ?_⟩
  have hm : ∀ k ∈ Finset.Ico 1 N, 100 * k / N ∈ Finset.range 100 := by
    intro k hk
    rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hn]
    exact Nat.mul_lt_mul_of_pos_left (Finset.mem_Ico.mp hk).2 (by decide)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun k => 100 * k / N) hm]
  refine (Finset.sum_le_sum (fun i hi => column_total hn hd hd' hl' hu'
    (Finset.mem_range.mp hi))).trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_div, ← Nat.cast_sum]
  have he : (↑(∑ i ∈ Finset.range 100, cell d i) : ℝ) ≤ 90000000 := by
    exact_mod_cast (row_sum_lt hd hd').le
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he
    (by norm_num : (0 : ℝ) ≤ 1000000)) (by positivity : 0 ≤ (N : ℝ) / 100 + 1)).trans ?_
  linarith

end BerryEsseen.VanBeek
