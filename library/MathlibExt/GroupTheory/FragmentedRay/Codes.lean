/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FragmentedRay.Ports
public import MathlibExt.GroupTheory.GeneratorsGrowthRate
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Log

/-!
# Subexponential growth from the port tables

At scale `j`, a tile has `4 * 16^j` sites and each traversal table has at most
`⌈10 n (2/3)^j⌉` rows. Choose `j` so that `256^j ≤ n < 256^(j+1)`. The number of rows
per letter then decays geometrically while the logarithm of the row alphabet grows linearly.
-/

@[expose] public section
noncomputable section
namespace FragmentedRay
open Filter Topology Group
open MathlibExt.GroupTheory.JustInfiniteIntermediateGrowthBranchKourovka15Problem17Wanted

private theorem code_size (k n m B : ℕ) (hn : n + 1 ≤ B) (hb : 10 ≤ B)
    (hk : 4 * 2 ^ k + 1 ≤ B) :
    Nat.card (Word.Code n k m) ≤ B ^ (375 * 2 ^ k + 18 * m) := by
  have ha : Fintype.card (Word.Answer n k) ≤ B ^ 3 := by
    simp only [Word.Answer, Fintype.card_prod, Fintype.card_fin]
    calc
      _ ≤ B * (B * B) := by gcongr; omega
      _ = _ := by ring
  have hkey : Fintype.card (Word.Key n) ≤ B ^ 2 := by
    simp only [Word.Key, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    rw [sq]
    exact Nat.mul_le_mul hn hb
  have hrow : Fintype.card (Option (Word.Key n × (Option (Fin 4) → Word.Answer n k))) ≤
      B ^ 18 := by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fun, Fintype.card_option,
      Fintype.card_fin]
    calc
      _ ≤ B ^ 2 * (B ^ 3) ^ (4 + 1) + 1 := by gcongr
      _ = B ^ 17 + 1 := by ring
      _ ≤ B ^ 18 := Nat.pow_lt_pow_right (by omega) (by decide)
  have hi : Fintype.card (Word.Initial k) = 125 * 2 ^ k := by
    simp only [Word.Initial, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    ring
  rw [Nat.card_eq_fintype_card]
  unfold Word.Code
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, hi, Fintype.card_fin]
  calc
    _ ≤ (B ^ 3) ^ (125 * 2 ^ k) * (B ^ 18) ^ m := by gcongr
    _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring

private theorem log_bound {n j : ℕ} (lo : 256 ^ j ≤ n) (hi : n < 256 ^ (j + 1)) :
    Real.log (family.growth n) / n ≤
      1700 * Real.log 256 * (((j : ℝ) + 2) * (2 / 3 : ℝ) ^ j) := by
  let m := ⌈10 * (n : ℝ) * (2 / 3 : ℝ) ^ j⌉₊
  have hn : 0 < n := lt_of_lt_of_le (by positivity) lo
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have hl : (2 : ℕ) ^ (2 + 4 * j) = 4 * 16 ^ j := by rw [pow_add, pow_mul]; rfl
  have hb : 4 * 2 ^ (2 + 4 * j) + 1 ≤ 256 ^ (j + 2) := by
    have h := Nat.pow_le_pow_left (by decide : 16 ≤ 256) j
    have h' : 0 < 256 ^ j := by positivity
    rw [hl, pow_add 256]
    omega
  have hcode : family.growth n ≤ (256 ^ (j + 2)) ^ (375 * 2 ^ (2 + 4 * j) + 18 * m) := by
    apply (Word.ball_le_codes (k := 2 + 4 * j) (m := m) (n := n) (by omega) ?_).trans
    · apply code_size
      · exact (show n + 1 ≤ 256 ^ (j + 1) from hi).trans
          (Nat.pow_le_pow_right (by decide) (by omega))
      · exact (show 10 ≤ 256 ^ 1 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
      · exact hb
    · intro w
      exact Nat.cast_le.mp ((w.arrivals_bound n j).trans (Nat.le_ceil _))
  have hg : (0 : ℝ) < family.growth n := by
    exact_mod_cast family.growth_pos_of_finite family.finite_wordLength_le n
  have H := Real.log_le_log hg (Nat.cast_le.mpr hcode)
  rw [hl] at H
  push_cast at H
  rw [Real.log_pow, Real.log_pow] at H
  push_cast at H
  have L : (16 : ℝ) ^ j ≤ n * (2 / 3 : ℝ) ^ j := by
    calc
      _ ≤ (256 * (2 / 3) : ℝ) ^ j := by gcongr; norm_num
      _ = (256 : ℝ) ^ j * (2 / 3) ^ j := mul_pow _ _ _
      _ ≤ _ := by gcongr; exact_mod_cast lo
  have M : (m : ℝ) < 10 * n * (2 / 3 : ℝ) ^ j + 1 := Nat.ceil_lt_add_one (by positivity)
  have e : 375 * (4 * (16 : ℝ) ^ j) + 18 * m ≤ 1700 * n * (2 / 3 : ℝ) ^ j := by
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 16) (n := j)]
  apply (div_le_iff₀ hp).mpr
  apply H.trans
  calc
    _ ≤ (1700 * n * (2 / 3 : ℝ) ^ j) * ((j + 2) * Real.log 256) := by
      exact mul_le_mul_of_nonneg_right e
        (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num)))
    _ = _ := by ring

private theorem normalized :
    Tendsto (fun n : ℕ => Real.log (family.growth n) / n) atTop (𝓝 0) := by
  have t : Tendsto (fun j : ℕ => ((j : ℝ) + 2) * (2 / 3 : ℝ) ^ j) atTop (𝓝 0) := by
    have a : (0 : ℝ) ≤ 2 / 3 := by norm_num
    have b : (2 / 3 : ℝ) < 1 := by norm_num
    simpa [add_mul] using (tendsto_pow_const_mul_const_pow_of_lt_one 1 a b).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one a b).const_mul 2)
  have u : Tendsto (Nat.log 256) atTop atTop := by
    refine tendsto_atTop.2 fun i => ?_
    filter_upwards [eventually_ge_atTop (256 ^ i)] with n hn
    simpa [Nat.log_pow (by decide : 1 < 256)] using Nat.log_mono_right (b := 256) hn
  have v := (t.comp u).const_mul (1700 * Real.log 256)
  rw [mul_zero] at v
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds v ?_ ?_
  · exact Eventually.of_forall fun n => div_nonneg (Real.log_nonneg (by
      exact_mod_cast family.growth_pos_of_finite family.finite_wordLength_le n)) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact log_bound (Nat.pow_log_le_self 256 (by omega : n ≠ 0))
      (Nat.lt_pow_succ_log_self (by decide) n)

private theorem normalized_of_family {k : ℕ} (P : Generators rayGroup (Fin k)) :
    Tendsto (fun n : ℕ => Real.log (P.growth n) / n) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := P.growth_le_growth_mul family family.finite_wordLength_le
  let L := K + 1
  have hL : 0 < L := Nat.succ_pos _
  have t : Tendsto (fun n => L * n) atTop atTop := by
    refine tendsto_atTop.2 fun i => ?_
    filter_upwards [eventually_ge_atTop i] with n hn
    exact hn.trans (Nat.le_mul_of_pos_left n hL)
  have h := (normalized.comp t).const_mul (L : ℝ)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · exact Eventually.of_forall fun n => div_nonneg (Real.log_nonneg (by
      exact_mod_cast P.growth_pos_of_finite P.finite_wordLength_le n)) (by positivity)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have H : P.growth n ≤ family.growth (L * n) := by
      apply (hK n).trans
      have := family.finite_wordLength_le (L * n)
      exact Nat.card_le_card_of_injective
        (fun g => ⟨g.1, g.2.trans (Nat.mul_le_mul_right n (Nat.le_succ K))⟩)
        (fun a b e => Subtype.ext (by simpa using congrArg Subtype.val e))
    have hp : (0 : ℝ) < P.growth n := by
      exact_mod_cast P.growth_pos_of_finite P.finite_wordLength_le n
    apply (div_le_div_of_nonneg_right (Real.log_le_log hp (Nat.cast_le.mpr H))
      (Nat.cast_nonneg n)).trans
    change _ ≤ L * (Real.log (family.growth (L * n)) / (↑(L * n) : ℝ))
    rw [Nat.cast_mul]
    exact le_of_eq (by field_simp)

/-- Every generating family of the fragmented ray group indexed by `Fin k` has exponential
growth rate one. -/
theorem rate_eq_one {k : ℕ} (P : Generators rayGroup (Fin k)) : growthRate P = 1 := by
  have h := (Real.continuous_exp.tendsto 0).comp (normalized_of_family P)
  rw [Real.exp_zero] at h
  apply Tendsto.limsup_eq
  refine h.congr fun n => ?_
  have hpos : (0 : ℝ) < P.growth n := by
    exact_mod_cast P.growth_pos_of_finite P.finite_wordLength_le n
  change Real.exp (Real.log (P.growth n) / n) = (P.growth n : ℝ) ^ ((1 : ℝ) / n)
  rw [Real.rpow_def_of_pos hpos, div_eq_mul_inv, one_div]

end FragmentedRay
