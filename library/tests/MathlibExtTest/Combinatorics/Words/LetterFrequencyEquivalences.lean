/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.LetterFrequencyEquivalences
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for the equivalence of letter frequencies and position growth -/

open Filter Topology MetaMathlibExt

-- The period baa gives different frequencies to the two letters.
private def baa (i : ℕ) : Bool := decide (i % 3 ≠ 0)

private theorem baa_counts (m : ℕ) :
    letterCount baa false m = (m + 2) / 3 ∧ letterCount baa true m = 2 * m / 3 := by
  induction m with
  | zero => simp [letterCount_zero]
  | succ m ih =>
    rw [letterCount_succ baa false, letterCount_succ baa true, ih.1, ih.2]
    have hr : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hr with hr | hr | hr <;> simp [baa, hr] <;> omega

-- The remainder after division by three contributes at most one to the count error.
private theorem tendsto_count_ratio (f : ℕ → ℕ) (k c : ℕ) (hc : c ≤ 2)
    (h : ∀ m, f m = (k * m + c) / 3) :
    Tendsto (fun m : ℕ => (f m : ℝ) / m) atTop (𝓝 ((k : ℝ) / 3)) := by
  have hsmall := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hbounds : ∀ᶠ m : ℕ in atTop,
      (k : ℝ) / 3 - 1 / m ≤ (f m : ℝ) / m ∧ (f m : ℝ) / m ≤ (k : ℝ) / 3 + 1 / m := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hdecomp := Nat.mod_add_div (k * m + c) 3
    rw [← h m] at hdecomp
    have hsum : (((k * m + c) % 3 : ℕ) : ℝ) + 3 * (f m : ℝ) = (k : ℝ) * m + c := by
      exact_mod_cast hdecomp
    have hrem : (((k * m + c) % 3 : ℕ) : ℝ) < 3 := by
      exact_mod_cast Nat.mod_lt (k * m + c) (by decide : 0 < 3)
    have hnonneg : 0 ≤ (((k * m + c) % 3 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hc' : (c : ℝ) ≤ 2 := by exact_mod_cast hc
    have hc₀ : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    constructor
    · apply (le_div_iff₀ hm').2
      rw [sub_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hm'.ne']
      linarith
    · apply (div_le_iff₀ hm').2
      rw [add_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hm'.ne']
      linarith
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using (tendsto_const_nhds (x := (k : ℝ) / 3)).sub hsmall)
    (by simpa only [add_zero] using (tendsto_const_nhds (x := (k : ℝ) / 3)).add hsmall)
    (hbounds.mono fun _ hm => hm.1) (hbounds.mono fun _ hm => hm.2)

private theorem baa_false_frequency :
    Tendsto (fun m : ℕ => (letterCount baa false m : ℝ) / m) atTop (𝓝 (1 / 3)) := by
  simpa only [Nat.cast_one] using
    tendsto_count_ratio _ 1 2 (by decide) (fun m => by simpa only [one_mul] using (baa_counts m).1)

private theorem baa_true_frequency :
    Tendsto (fun m : ℕ => (letterCount baa true m : ℝ) / m) atTop (𝓝 (2 / 3)) :=
  tendsto_count_ratio _ 2 0 (by decide) (fun m => by simpa only [add_zero] using (baa_counts m).2)

-- Compute both position limits independently of Theorem 30 using the single-letter API.
example (hw : BothLettersInfinite baa) :
    Tendsto (fun n : ℕ => (letterPosition baa false n : ℝ) / n) atTop (𝓝 3) ∧
    Tendsto (fun n : ℕ => (letterPosition baa true n : ℝ) / n) atTop (𝓝 (3 / 2)) := by
  constructor
  · have h := ((tendsto_letterCount_div_iff_tendsto_letterPosition_div hw false).1
      (1 / 3) (by norm_num) (by norm_num)).mp baa_false_frequency
    norm_num at h ⊢
    exact h
  · have h := ((tendsto_letterCount_div_iff_tendsto_letterPosition_div hw true).1
      (2 / 3) (by norm_num) (by norm_num)).mp baa_true_frequency
    convert h using 2; norm_num

-- A client can pass from the frequency of b to the position growth of a.
example (hw : BothLettersInfinite baa) :
    Tendsto (fun n : ℕ => (letterPosition baa true n : ℝ) / n) atTop (𝓝 (3 / 2)) := by
  have h := ((letter_frequency_tfae (w := baa) (hw := hw) (d := 1 / 3)
    (hd₀ := by norm_num) (hd₁ := by norm_num)).out 1 4).mp baa_false_frequency
  convert h using 2; norm_num

-- There is one occurrence of b, at position 1, and no others.
private def oneB (i : ℕ) : Bool := decide (i ≠ 1)

private theorem oneB_false_set : {i | oneB i = false} = ({1} : Set ℕ) := by
  ext i
  simp [oneB]

example : ¬ BothLettersInfinite oneB := by
  intro h
  have hfalse := h.2
  rw [oneB_false_set] at hfalse
  exact (Set.finite_singleton 1).not_infinite hfalse

private theorem oneB_false_position_zero (n : ℕ) (hn : 2 ≤ n) :
    letterPosition oneB false n = 0 := by
  have hf : (Set.ofPred (fun i => oneB i = false)).Finite := by
    rw [oneB_false_set]
    exact Set.finite_singleton 1
  have hfin : hf.toFinset = {1} := by
    ext i
    rw [Set.Finite.mem_toFinset]
    change i ∈ {j | oneB j = false} ↔ i ∈ ({1} : Finset ℕ)
    rw [oneB_false_set]
    simp
  unfold letterPosition
  exact Nat.nth_of_card_le hf (by rw [hfin, Finset.card_singleton]; omega)

-- The companion applies without an infinitude witness and relates two false limits.
example :
    (¬ Tendsto (fun m : ℕ => (letterCount oneB false m : ℝ) / m) atTop (𝓝 (1 / 2))) ∧
    (¬ Tendsto (fun n : ℕ => (letterPosition oneB false n : ℝ) / n) atTop (𝓝 (1 / (1 / 2)))) := by
  have hzero : Tendsto (fun n : ℕ => (letterPosition oneB false n : ℝ) / n) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    simp [oneB_false_position_zero n hn]
  have hpos : ¬ Tendsto (fun n : ℕ => (letterPosition oneB false n : ℝ) / n)
      atTop (𝓝 (1 / (1 / 2))) := fun h => by
    have he := tendsto_nhds_unique h hzero
    norm_num at he
  have ht := letter_frequency_tfae_all_words (w := oneB) (d := 1 / 2)
    (hd₀ := by norm_num) (hd₁ := by norm_num)
  exact ⟨fun h => hpos ((ht.out 1 3).mp h), hpos⟩

-- A fixed point of the substitution sending both letters to baa has the computed frequency.
example (hfix : IsSubstitutionImage (fun _ => [false, true, true]) baa baa) :
    Tendsto (fun m : ℕ => (letterCount baa true m : ℝ) / m) atTop (𝓝 (2 / 3)) := by
  have h := tendsto_letterCount_div_of_primitive_substitution (fun _ => [false, true, true])
    ⟨1, fun i j => by fin_cases i <;> fin_cases j <;> simp⟩ (u := 2) (c := 3) (by norm_num)
    (by ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]) hfix
  convert h using 2; norm_num

-- The identity substitution is not primitive, since neither image contains the other letter.
example : ¬ ∃ p, ∀ i j, 0 < ((!![[true].count true, [false].count true;
    [true].count false, [false].count false] : Matrix (Fin 2) (Fin 2) ℕ) ^ p) i j := fun h => by
  simpa using (count_pos_of_primitive_substitution (fun x => [x]) h).1
