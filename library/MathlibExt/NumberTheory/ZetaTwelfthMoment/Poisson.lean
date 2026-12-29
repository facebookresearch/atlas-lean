/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZetaTwelfthMoment.Sampling
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Error of Poisson truncation on a shell

The zero mode costs `X/T` for each of at most `64T/X` positive differences. For the
high frequencies the summable majorant factors into two reciprocal squares. The error
is thus bounded independently of the shell, the window scale and the height.
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMoment

open Finset
open scoped SchwartzMap FourierTransform

/-- Signed sum over the positive index differences in one shell. -/
@[expose] public def shellSum (A : 𝓢(ℝ, ℂ)) (T X G t : ℝ) : ℂ :=
  ∑ h ∈ Icc 1 ⌊64 * T / X⌋₊, (-1 : ℂ) ^ h * samples A T X G t h

private lemma bounds_of_index {T X : ℝ} (hT : 0 < T) (hX : 2 ≤ X) {h : ℕ}
    (hh : h ∈ Icc 1 ⌊64 * T / X⌋₊) :
    0 < (h : ℝ) ∧ h * X / (32 * T) ∈ Set.Icc (0 : ℝ) 2 := by
  have hx : 0 < X := by linarith
  have hhr : 0 < (h : ℝ) := by exact_mod_cast (mem_Icc.mp hh).1
  have hhi := (Nat.le_floor_iff (by positivity : 0 ≤ 64 * T / X)).mp (mem_Icc.mp hh).2
  rw [le_div_iff₀ hx] at hhi
  exact ⟨hhr, by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

private lemma beyond {T X t : ℝ} (hT : 0 < T) (hX : 0 < X) (ht : t ∈ Set.Icc (T / 2) (3 * T))
    {m : ℤ} (hm : m ≠ 0) (h : m ∉ modes ⌊10 * T / X ^ 2⌋₊) :
    |t / X| ≤ |(m : ℝ) * X| := by
  have hlt : ⌊10 * T / X ^ 2⌋₊ < m.natAbs :=
    lt_of_not_ge fun he ↦ h (mem_modes.mpr ⟨hm, he⟩)
  have hb := Nat.lt_of_floor_lt hlt
  rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs,
    div_lt_iff₀ (by positivity)] at hb
  rw [abs_div, abs_mul, abs_of_pos hX, abs_of_pos (by linarith [ht.1] : 0 < t), div_le_iff₀ hX]
  linarith [ht.2]

private lemma tail_bound {T X t C : ℝ} (hT : 0 < T) (hx : 0 < X) (h1 : 1 ≤ X)
    (ht : t ∈ Set.Icc (T / 2) (3 * T)) (f : ℤ → ℂ)
    (hf : ∀ m : ℤ, m ≠ 0 → |t / X| ≤ |(m : ℝ) * X| → ((m : ℝ) * X) ^ 2 * ‖f m‖ ≤ C)
    {h : ℕ} (hh : 0 < h) (k : ℤ) (hk : k ≠ 0) (hm : (h : ℤ) * k ∉ modes ⌊10 * T / X ^ 2⌋₊) :
    ‖f (h * k)‖ ≤ C * (1 / (h : ℝ) ^ 2) * (1 / (k : ℝ) ^ 2) := by
  have hi : (h : ℤ) * k ≠ 0 := mul_ne_zero (by exact_mod_cast hh.ne') hk
  have he := hf _ hi (beyond hT hx ht hi hm)
  have hhr : 0 < (h : ℝ) := by exact_mod_cast hh
  have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  rw [Int.cast_mul, Int.cast_natCast, mul_pow, mul_pow] at he
  have hl : 1 ≤ X ^ 2 := one_le_pow₀ h1
  have hr : (h : ℝ) ^ 2 * (k : ℝ) ^ 2 * ‖f (h * k)‖ ≤ C := by
    refine le_trans ?_ he
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hl) (norm_nonneg _)
  rw [mul_one_div, mul_one_div, le_div_iff₀ (sq_pos_of_ne_zero hkr),
    le_div_iff₀ (by positivity)]
  linarith only [hr]

private lemma total_error {T X C : ℝ} (hT : 0 < T) (hx : 0 < X) (hC : 0 < C) :
    ∑ h ∈ Icc 1 ⌊64 * T / X⌋₊, (2 * C * X / T + C * (1 / (h : ℝ) ^ 2) *
      ∑' k : ℤ, 1 / (k : ℝ) ^ 2) ≤ 128 * C + C * (∑' h : ℕ, 1 / (h : ℝ) ^ 2) *
        ∑' k : ℤ, 1 / (k : ℝ) ^ 2 := by
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel,
    ← sum_mul, ← mul_sum]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Summable.sum_le_tsum _ (fun _ _ ↦ by positivity)
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ)))) hC.le)
    (tsum_nonneg (fun _ ↦ by positivity)))
  exact (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ 64 * T / X))
    (by positivity : 0 ≤ 2 * C * X / T)).trans_eq (by field_simp; ring)

/-- **Uniform error after divisor grouping.** For each Schwartz function `A` there exists
`K > 0` such that for `T > 0`, `T/2 ≤ t ≤ 3T`, `X ≥ 2` and `0 ≤ G/X ≤ 2`, the signed sample
sum on the shell differs from the retained nonzero modes up to `⌊10T/X²⌋` by at most `K`
in norm. -/
public theorem shellSum_error (A : 𝓢(ℝ, ℂ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ T X G t : ℝ, 0 < T → 2 ≤ X → G / X ∈ Set.Icc (0 : ℝ) 2 →
      t ∈ Set.Icc (T / 2) (3 * T) →
      ‖shellSum A T X G t - retained A ⌊10 * T / X ^ 2⌋₊ X G t‖ ≤ K := by
  obtain ⟨C, hC, hdecay⟩ := shell_decay A
  have hz : 0 ≤ ∑' k : ℤ, 1 / (k : ℝ) ^ 2 := tsum_nonneg fun _ ↦ by positivity
  have hn : 0 ≤ ∑' k : ℕ, 1 / (k : ℝ) ^ 2 := tsum_nonneg fun _ ↦ by positivity
  refine ⟨128 * C + C * (∑' h : ℕ, 1 / (h : ℝ) ^ 2) * ∑' k : ℤ, 1 / (k : ℝ) ^ 2,
    by positivity, ?_⟩
  intro T X G t hT hX hg ht
  have hx : 0 < X := by linarith
  have h1 : 1 ≤ X := by linarith
  have ht0 : 0 < t := by linarith [ht.1]
  let M := ⌊10 * T / X ^ 2⌋₊
  let H := ⌊64 * T / X⌋₊
  have hMH : M ≤ H := by
    apply Nat.floor_mono
    field_simp
    linarith
  let g := fun m : ℤ ↦ 𝓕 (piece A X G 0 t) m
  change ‖shellSum A T X G t - ∑ m ∈ modes M, divisorSign m * g m‖ ≤ _
  rw [← group_multiples hMH, shellSum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans (total_error hT hx hC))
  intro h hh
  obtain ⟨hhr, hd⟩ := bounds_of_index hT hX hh
  have hp : 0 < h := (mem_Icc.mp hh).1
  let d := (h : ℝ) * X / (32 * T)
  let f := fun m : ℤ ↦ 𝓕 (piece A X G d t) m
  obtain ⟨h0, hf⟩ := hdecay X hx G d t h1 hg hd
  simp only [SchwartzMap.fourier_coe] at h0 hf
  rw [← mul_sub, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    samples_poisson A hT hx hp]
  refine truncate_multiples (f := f) (g := g) hp (by positivity) ?_ ?_ ?_
  · change ‖𝓕 (piece A X G d t) ((0 : ℤ) : ℝ)‖ ≤ _
    rw [Int.cast_zero]
    rw [abs_of_pos (div_pos ht0 hx)] at h0
    have hz' : ‖𝓕 (piece A X G d t) 0‖ ≤ C / (t / X) :=
      (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact h0)
    refine hz'.trans ?_
    rw [div_div_eq_mul_div, div_le_div_iff₀ ht0 hT]
    linarith [mul_le_mul_of_nonneg_left ht.1 (mul_pos hC hx).le]
  · intro k hk
    obtain ⟨h0, hle⟩ := mem_modes.mp hk
    have hdvd : h ∣ ((h : ℤ) * k).natAbs := by simp [Int.natAbs_mul]
    have hm := (Nat.le_of_dvd (Int.natAbs_pos.mpr h0) hdvd).trans hle
    have he := (Nat.le_floor_iff (by positivity : 0 ≤ 10 * T / X ^ 2)).mp hm
    simp only [f, g, d, piece_plateau A hT hX he]
  · refine tail_bound hT hx h1 ht f ?_ hp
    intro m hm hmt
    exact hf m (by exact_mod_cast hm) hmt

end MetaMathlibExt.ZetaTwelfthMoment
