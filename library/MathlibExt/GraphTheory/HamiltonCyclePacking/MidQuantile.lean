/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.LogQuantile

import MathlibExt.GraphTheory.HamiltonCyclePacking.BinomialTail
import MathlibExt.GraphTheory.HamiltonCyclePacking.Deviation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Quantiles of a binomial variable with a mean above the logarithm
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

/- The lower tail below the mean. -/
private theorem binC_far {m j : ℕ} {p s : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hM : 0 < m * p)
    (hs0 : 0 < s)
    (hs : s ≤ 2 * (m * p)) (hj : j ≤ m * p - s) :
    binC m p j ≤ 2 * Real.exp (-(s ^ 2 / (4 * (m * p)))) := by
  classical
  rw [binC_eq_pr]
  refine (pr_mono h0 h1 fun S hS h => ?_).trans (pr_card_deviation (E := range m) (T := range m)
    Subset.rfl h0 h1 hM (by rw [card_range, mul_comm]) hs0 hs)
  rw [inter_eq_left.mpr hS, card_range]
  have h5 : (#S : ℝ) ≤ j := by exact_mod_cast h
  exact le_abs.mpr (.inr (by linarith))

/- The ratio of successive weights above a point. -/
private theorem binW_ratio_above {m i q : ℕ} {p y : ℝ} (h0 : 0 ≤ p) (h1 : p < 1) (hy : 0 ≤ y)
    (h : (m : ℝ) * p + 1 ≤ (i + 1) * (1 + y * (1 - p))) :
    binW m p (i + q) ≤ (1 + y) ^ q * binW m p i := by
  have hq : 0 < 1 - p := by linarith
  induction q with
  | zero => simp
  | succ q ih =>
    have h2 : binW m p (i + q + 1) ≤ (1 + y) * binW m p (i + q) := by
      rcases Nat.lt_or_ge (i + q) m with hi | hi
      · have h3 := binW_succ hi p
        have h4 : 0 < ((i + q : ℕ) + 1 : ℝ) * (1 - p) := by positivity
        have h5 : ((m : ℝ) - (i + q : ℕ)) * p ≤ (1 + y) * (((i + q : ℕ) + 1) * (1 - p)) := by
          have h6 : (m : ℝ) * p + 1 ≤ ((i + q : ℕ) + 1) * (1 + y * (1 - p)) := by
            refine h.trans ?_
            have : (0 : ℝ) ≤ 1 + y * (1 - p) := by positivity
            gcongr
            linarith [Nat.cast_nonneg (α := ℝ) q]
          linarith
        have h6 : 0 ≤ binW m p (i + q) := binW_nonneg h0 h1.le _
        have h7 : binW m p (i + q + 1) * (((i + q : ℕ) + 1) * (1 - p)) ≤
            (1 + y) * binW m p (i + q) * (((i + q : ℕ) + 1) * (1 - p)) := by
          rw [h3]
          calc binW m p (i + q) * (((m : ℝ) - (i + q : ℕ)) * p) ≤
              binW m p (i + q) * ((1 + y) * (((i + q : ℕ) + 1) * (1 - p))) := by gcongr
            _ = _ := by ring
        exact le_of_mul_le_mul_right h7 h4
      · rw [binW_eq_zero (by omega)]
        exact mul_nonneg (by linarith) (binW_nonneg h0 h1.le _)
    rw [← add_assoc, pow_succ]
    calc _ ≤ (1 + y) * binW m p (i + q) := h2
      _ ≤ (1 + y) * ((1 + y) ^ q * binW m p i) := by gcongr
      _ = _ := by ring

/-- For large `l`, `0 < p ≤ 1 / 2` and `mp ≥ 1000l`, there are cutoffs separated by a fixed
positive multiple of `√(mp l)` with cumulative weights at the lower and upper cutoffs respectively
at least `exp (-15l / 16)` and at most `exp (-7l / 8)`. -/
theorem exists_mid_quantiles : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ᶠ l : ℝ in Filter.atTop, ∀ (m : ℕ) (p : ℝ),
    0 < p → p ≤ 1 / 2 → 1000 * l ≤ m * p → ∃ T₂ t₀ : ℕ, binC m p T₂ ≤ Real.exp (-(7 / 8 * l)) ∧
      Real.exp (-(15 / 16 * l)) ≤ binC m p t₀ ∧ (t₀ : ℝ) + m₀ * √(m * p * l) ≤ T₂ := by
  refine ⟨1 / 2000, by norm_num, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (10 ^ 8)] with l hl m p p0 p1 hM
  have hl0 : 0 < l := by linarith
  obtain ⟨M, hMe⟩ : ∃ M, M = (m : ℝ) * p := ⟨_, rfl⟩
  rw [← hMe] at hM ⊢
  have hM0 : 0 < M := by linarith
  obtain ⟨y, hy⟩ : ∃ y, y = √(M * l) := ⟨_, rfl⟩
  rw [← hy]
  have hy0 : 0 < y := by rw [hy]; positivity
  have hy2 : y ^ 2 = M * l := by rw [hy]; exact Real.sq_sqrt (by positivity)
  have hyM : 30 * y ≤ M := by
    have h1 : (30 * y) ^ 2 ≤ M ^ 2 := by
      calc (30 * y) ^ 2 = M * (900 * l) := by rw [mul_pow, hy2]; ring
        _ ≤ M * M := by gcongr; linarith
        _ = M ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (by positivity) hM0.le (by norm_num)).mp h1
  have hyl : 30 * l ≤ y := by
    have h1 : (30 * l) ^ 2 ≤ y ^ 2 := by
      calc (30 * l) ^ 2 = 900 * l * l := by ring
        _ ≤ M * l := by gcongr; linarith
        _ = y ^ 2 := hy2.symm
    exact (pow_le_pow_iff_left₀ (by positivity) hy0.le (by norm_num)).mp h1
  have hmM : M ≤ m := by
    rw [hMe]; exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith)
  have hfar : ∀ j : ℕ, (j : ℝ) ≤ M - 4 * y → binC m p j ≤ 2 * Real.exp (-(4 * l)) := by
    intro j hj
    refine (binC_far p0.le (by linarith) (by rw [← hMe]; exact hM0) (s := 4 * y) (by positivity)
      (by rw [← hMe]; linarith) (by rw [← hMe]; exact hj)).trans (le_of_eq ?_)
    rw [← hMe, mul_pow, hy2]
    congr 3
    field_simp
  -- the step
  obtain ⟨q, hq1, hq2⟩ : ∃ q : ℕ, 1 / 2000 * y + 1 ≤ q ∧ (q : ℝ) ≤ 1 / 1000 * y :=
    ⟨⌈1 / 2000 * y + 1⌉₊, Nat.le_ceil _, by
      have := Nat.ceil_lt_add_one (show 0 ≤ 1 / 2000 * y + 1 by positivity)
      linarith⟩
  have he4 : 4 * Real.exp (-(4 * l)) ≤ Real.exp (-(7 / 8 * l)) := by
    have h1 : Real.exp (-(4 * l)) = Real.exp (-(7 / 8 * l)) * Real.exp (-(25 / 8 * l)) := by
      rw [← Real.exp_add]; ring_nf
    have h2 : Real.exp (-(25 / 8 * l)) ≤ 1 / 4 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.add_one_le_exp (25 / 8 * l)
      norm_num; linarith
    rw [h1]
    have := Real.exp_pos (-(7 / 8 * l))
    nlinarith
  -- the largest point with a small tail
  have hsmall : binC m p q ≤ Real.exp (-(7 / 8 * l)) := by
    refine (hfar q (by linarith)).trans ?_
    linarith [Real.exp_pos (-(4 * l))]
  have hlast : ¬ binC m p m ≤ Real.exp (-(7 / 8 * l)) := by
    rw [binC_self, not_le]
    have h5 := Real.exp_lt_exp.mpr (show -(7 / 8 * l) < 0 by linarith)
    rwa [Real.exp_zero] at h5
  obtain ⟨T, hqT, hT1, hT2⟩ : ∃ T, q ≤ T ∧ binC m p T ≤ Real.exp (-(7 / 8 * l)) ∧
      ¬ binC m p (T + 1) ≤ Real.exp (-(7 / 8 * l)) := by
    by_contra hno
    push Not at hno
    have h5 : ∀ T, q ≤ T → binC m p T ≤ Real.exp (-(7 / 8 * l)) := by
      intro T hT
      induction T, hT using Nat.le_induction with
      | base => exact hsmall
      | succ T hT ih => exact hno T hT ih
    refine hlast (h5 m ?_)
    have h6 : (q : ℝ) ≤ m := by linarith
    exact_mod_cast h6
  refine ⟨T, T + 1 - q, hT1, ?_, ?_⟩
  swap
  · rw [Nat.cast_sub (by omega)]; push_cast; linarith
  -- the tail at the smaller point
  obtain ⟨t, ht⟩ : ∃ t, t = T + 1 - q := ⟨_, rfl⟩
  have htT : T + 1 = t + q := by omega
  rw [← ht]
  rw [htT, not_le] at hT2
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = ⌊M - 5 * y⌋₊ := ⟨_, rfl⟩
  have hL1 : (L : ℝ) ≤ M - 5 * y := by rw [hL]; exact Nat.floor_le (by linarith)
  have hL2 : M - 5 * y ≤ L + 1 := by rw [hL]; exact (Nat.lt_floor_add_one _).le
  have hfar' := hfar (L + q) (by push_cast; linarith)
  have hstep : ∀ i, L ≤ i → binW m p (i + q) ≤ Real.exp (1 / 32 * l) * binW m p i := by
    intro i hi
    have hi' : (L : ℝ) ≤ i := by exact_mod_cast hi
    have h1 := binW_ratio_above (m := m) (i := i) (q := q) (p := p) (y := 20 * y / M) p0.le
      (by linarith) (by positivity) (by
        rw [← hMe]
        have h2 : M - 5 * y ≤ (i : ℝ) + 1 := by linarith
        have h3 : 1 / 2 ≤ 1 - p := by linarith
        have h4 : 1 + 10 * y / M ≤ 1 + 20 * y / M * (1 - p) := by
          have : 10 * y / M = 20 * y / M * (1 / 2) := by ring
          rw [this]; gcongr
        have h5 : M + 1 ≤ (M - 5 * y) * (1 + 10 * y / M) := by
          have h6 : (M - 5 * y) * (1 + 10 * y / M) = M + 5 * y - 50 * y ^ 2 / M := by
            field_simp; ring
          have h7 : 50 * y ^ 2 / M ≤ 4 * y := by
            rw [div_le_iff₀ hM0]
            nlinarith
          rw [h6]; linarith
        calc M + 1 ≤ (M - 5 * y) * (1 + 10 * y / M) := h5
          _ ≤ (i + 1) * (1 + 20 * y / M * (1 - p)) := by gcongr)
    refine h1.trans ?_
    have h8 : 0 ≤ binW m p i := binW_nonneg p0.le (by linarith) i
    gcongr
    calc (1 + 20 * y / M) ^ q ≤ Real.exp (20 * y / M) ^ q := by
          gcongr; linarith [Real.add_one_le_exp (20 * y / M)]
      _ = Real.exp (q * (20 * y / M)) := by rw [← Real.exp_nat_mul]
      _ ≤ _ := by
          refine Real.exp_le_exp.mpr ?_
          calc (q : ℝ) * (20 * y / M) ≤ 1 / 1000 * y * (20 * y / M) := by gcongr
            _ = 1 / 50 * (y ^ 2 / M) := by ring
            _ = 1 / 50 * l := by rw [hy2]; field_simp
            _ ≤ _ := by linarith
  have hnn : ∀ i, 0 ≤ binW m p i := fun i => binW_nonneg p0.le (by linarith) i
  have key : binC m p (t + q) ≤ binC m p (L + q) + Real.exp (1 / 32 * l) * binC m p t := by
    rcases Nat.lt_or_ge t L with h | h
    · have h1 := binC_mono (m := m) p0.le (by linarith : p ≤ 1) (show t + q ≤ L + q by omega)
      have h2 : 0 ≤ binC m p t := by rw [binC_eq_sum]; exact sum_nonneg fun i _ => hnn i
      have h3 := mul_nonneg (Real.exp_pos (1 / 32 * l)).le h2
      linarith
    · rw [binC_eq_sum m p (t + q), show t + q + 1 = (L + q) + (t + 1 - L) by omega, sum_range_add]
      refine add_le_add ?_ ?_
      · rw [binC_eq_sum]
        exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega)) fun i _ _ => hnn i
      · rw [binC_eq_sum, mul_sum]
        have h4 : ∑ i ∈ range (t + 1 - L), binW m p (L + q + i) ≤
            ∑ i ∈ range (t + 1 - L), Real.exp (1 / 32 * l) * binW m p (L + i) := by
          refine sum_le_sum fun i _ => ?_
          rw [show L + q + i = (L + i) + q by ring]
          exact hstep _ (Nat.le_add_right _ _)
        refine h4.trans ?_
        have h5 := sum_range_add (fun i => Real.exp (1 / 32 * l) * binW m p i) L (t + 1 - L)
        rw [show L + (t + 1 - L) = t + 1 by omega] at h5
        rw [h5]
        exact le_add_of_nonneg_left (sum_nonneg fun i _ => mul_nonneg (Real.exp_pos _).le (hnn i))
  have h6 : Real.exp (-(7 / 8 * l)) / 2 ≤ Real.exp (1 / 32 * l) * binC m p t := by linarith
  have h7 : Real.exp (-(15 / 16 * l)) * Real.exp (1 / 32 * l) ≤ Real.exp (-(7 / 8 * l)) / 2 := by
    rw [← Real.exp_add]
    have h8 : Real.exp (-(15 / 16 * l) + 1 / 32 * l) =
        Real.exp (-(7 / 8 * l)) * Real.exp (-(1 / 32 * l)) := by rw [← Real.exp_add]; ring_nf
    have h9 : Real.exp (-(1 / 32 * l)) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.add_one_le_exp (1 / 32 * l)
      norm_num; linarith
    rw [h8]
    have := Real.exp_pos (-(7 / 8 * l))
    nlinarith
  have h8 : Real.exp (1 / 32 * l) * Real.exp (-(15 / 16 * l)) ≤
      Real.exp (1 / 32 * l) * binC m p t := by linarith
  exact le_of_mul_le_mul_left h8 (Real.exp_pos _)

end MathlibExt.GraphTheory.HamiltonCyclePacking
