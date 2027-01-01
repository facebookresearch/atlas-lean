/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import MathlibExt.NumberTheory.SquarefreeBinomial.ResidueMoments
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A summable uniform bound for the middle columns

On an exceptional row the sum of the residue differences is at least
two fifths of the prime count. The moment bound then gives a factor
of the inverse eighth power of the count, plus a boundary error.
The polynomial exclusion makes both terms summably small in `k`.
-/

public section

open Finset Filter

namespace MathlibExt.NumberTheory.SquarefreeBinomial

/-- Rows `n < N` with `2k ≤ n` and squarefree `n.choose k`. -/
@[expose] def column (k N : ℕ) : Finset ℕ :=
  (range N).filter fun n => 2 * k ≤ n ∧ Squarefree (n.choose k)

private lemma lower_moment {k P : ℕ} (N : ℕ)
    (h : 147 / 100 * ((primeBlock P).card : ℝ) ≤ ∑ p ∈ primeBlock P, cutSum p k) :
    (column k N).card * (2 / 5 * ((primeBlock P).card : ℝ)) ^ 16 ≤
      ∑ n ∈ range N, (∑ p ∈ primeBlock P, residueDiff k p n) ^ 16 := by
  rw [← nsmul_eq_mul, ← sum_const]
  refine le_trans (sum_le_sum (s := column k N) (g := fun n =>
    (∑ p ∈ primeBlock P, residueDiff k p n) ^ 16) ?_) ?_
  · intro n hn
    obtain ⟨_, hn, hs⟩ := mem_filter.mp hn
    have hk : k ≤ n := by omega
    refine pow_le_pow_left₀ (by positivity) ((cut_imbalance hk hs h).trans (le_of_eq ?_)) _
    exact sum_congr rfl fun p hp => (residueDiff_eq hk (mem_filter.mp hp).2.pos).symm
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity

private noncomputable def momentConst : ℝ :=
  (2 * 2 ^ 48 * 3 ^ 16 + (2 ^ 8 * 8 ^ 16) * 3 ^ 16) / (2 / 5) ^ 16

private lemma moment_bound {A P N s t : ℝ} (hn : 0 ≤ N) (hs : 0 < s) (ht : 0 < t)
    (h₁ : t * P ^ 48 ≤ N) (h₂ : t ≤ s ^ 8)
    (h : A * (2 / 5 * s) ^ 16 ≤
      s ^ 16 * (2 * (2 * P) ^ 48 * 3 ^ 16) + s ^ 8 * (2 ^ 8 * 8 ^ 16) * (N * 3 ^ 16)) :
    A ≤ momentConst * (1 / t) * N := by
  have he : A * (2 / 5 * s) ^ 16 * t ≤
      (2 * 2 ^ 48 * 3 ^ 16 + (2 ^ 8 * 8 ^ 16) * 3 ^ 16) * s ^ 16 * N := by
    refine (mul_le_mul_of_nonneg_right h ht.le).trans ?_
    calc
      _ = 2 * 2 ^ 48 * 3 ^ 16 * s ^ 16 * (t * P ^ 48) +
          (2 ^ 8 * 8 ^ 16) * 3 ^ 16 * N * s ^ 8 * t := by ring
      _ ≤ 2 * 2 ^ 48 * 3 ^ 16 * s ^ 16 * N +
          (2 ^ 8 * 8 ^ 16) * 3 ^ 16 * N * s ^ 8 * s ^ 8 := by gcongr
      _ = _ := by ring
  apply le_of_mul_le_mul_right _ (show 0 < (2 / 5 * s) ^ 16 * t by positivity)
  rw [← mul_assoc]
  exact he.trans (le_of_eq (by unfold momentConst; field_simp))

private lemma scale_inequalities {k R s N : ℕ} (hr : 2 ≤ R) (hl : R ^ 256 ≤ k)
    (hu : k ≤ R ^ 257) (hc : R ^ 56 ≤ s) (hn : k ^ 16 ≤ N) :
    (k : ℝ) ^ (3 / 2 : ℝ) * (↑(R ^ 64) : ℝ) ^ 48 ≤ N ∧
      (k : ℝ) ^ (3 / 2 : ℝ) ≤ (s : ℝ) ^ 8 := by
  have hr' : 1 ≤ (R : ℝ) := by exact_mod_cast show 1 ≤ R by omega
  have hmono : Monotone (fun i : ℕ => (R : ℝ) ^ i) := fun _ _ h => pow_le_pow_right₀ hr' h
  have ht : (k : ℝ) ^ (3 / 2 : ℝ) ≤ (R : ℝ) ^ (56 * 8) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg k),
      show 3 / 2 * (↑(2 : ℕ) : ℝ) = (↑(3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg k)
      (by exact_mod_cast hu : (k : ℝ) ≤ R ^ 257) 3).trans ?_
    rw [← pow_mul, ← pow_mul]
    exact hmono (by decide : 257 * 3 ≤ 56 * 8 * 2)
  constructor
  · refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans ?_
    rw [Nat.cast_pow, ← pow_mul, ← pow_add]
    refine (hmono (by decide : 56 * 8 + 64 * 48 ≤ 256 * 16)).trans ?_
    dsimp only
    rw [pow_mul]
    exact_mod_cast (Nat.pow_le_pow_left hl 16).trans hn
  · refine ht.trans ?_
    rw [pow_mul]
    exact_mod_cast Nat.pow_le_pow_left hc 8

/-- There is a fixed `C ≥ 0` such that for every sufficiently large
natural column `k`, and for every cutoff `N`, at most `C N / k^(3/2)`
rows below `N` have `2k ≤ n` and squarefree `n.choose k`. -/
theorem column_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop, ∀ N : ℕ,
      ((column k N).card : ℝ) ≤ C * (1 / (k : ℝ) ^ (3 / 2 : ℝ)) * N := by
  have he : 0 ≤ momentConst := by unfold momentConst; positivity
  refine ⟨momentConst, he, ?_⟩
  filter_upwards [column_scale, eventually_ge_atTop 1] with k h hk
  obtain ⟨R, hr, hl, hu, hc, hh, hn⟩ := h
  intro N
  rcases (column k N).eq_empty_or_nonempty with hem | ⟨n, hn'⟩
  · rw [hem, card_empty, Nat.cast_zero]
    positivity
  obtain ⟨hn', hn₁, hn₂⟩ := mem_filter.mp hn'
  have hN := ((hn n hn₁ hn₂).trans (mem_range.mp hn')).le
  obtain ⟨h₁, h₂⟩ := scale_inequalities hr hl hu hc hN
  have hs : 0 < (primeBlock (R ^ 64)).card := (by positivity : 0 < R ^ 56).trans_le hc
  exact moment_bound (by positivity) (by positivity) (by positivity) h₁ h₂
    ((lower_moment N hh).trans (residue_moment k (R ^ 64) N))

/-- Suppose `w` is nonnegative and summable and there is one cutoff
`k₀` independent of `N` such that the finite set `S k N` has cardinality
at most `w k * N` for all `k ≥ k₀` and every `N`. For any positive `ε`,
the union for `K ≤ k ≤ N` has cardinality at most `ε N` for all large
`K`, uniformly in `N`. This uses the vanishing series tail `tendsto_sum_nat_add`. -/
theorem uniform_union {w : ℕ → ℝ} (hw : Summable w) (hw' : ∀ i, 0 ≤ w i)
    {S : ℕ → ℕ → Finset ℕ} (hs : ∀ᶠ k in atTop, ∀ N : ℕ, ((S k N).card : ℝ) ≤ w k * N)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K in atTop, ∀ N : ℕ, (((Ico K (N + 1)).biUnion fun k => S k N).card : ℝ) ≤ ε * N := by
  obtain ⟨K₀, h₀⟩ := eventually_atTop.1 hs
  filter_upwards [eventually_ge_atTop K₀, (tendsto_sum_nat_add w).eventually
    (gt_mem_nhds hε)] with K hk h
  intro N
  refine (Nat.cast_le.mpr (card_biUnion_le (s := Ico K (N + 1)) (t := fun i => S i N))).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum (fun i hi => h₀ i (hk.trans (mem_Ico.mp hi).1) N)).trans ?_
  rw [← sum_mul, sum_Ico_eq_sum_range]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  simp_rw [add_comm K]
  exact le_trans ((summable_nat_add_iff K).mpr hw |>.sum_le_tsum _ (fun _ _ => hw' _))
    (le_of_lt h)

/-- Given `ε > 0`, for every sufficiently large `K` and every `N` the
number of rows `n < N` admitting a squarefree coefficient in some column
`K ≤ k ≤ n/2` is at most `ε N`. -/
theorem middle_tail {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K in atTop, ∀ N : ℕ, (((Ico K (N + 1)).biUnion fun k => column k N).card : ℝ) ≤
      ε * N := by
  obtain ⟨C, hC, hc⟩ := column_bound
  exact uniform_union ((Real.summable_one_div_nat_rpow.mpr
    (by norm_num : (1 : ℝ) < 3 / 2)).mul_left C) (fun _ => by positivity) hc hε

end MathlibExt.NumberTheory.SquarefreeBinomial
