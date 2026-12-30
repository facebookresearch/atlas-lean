/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.BinomialLaw
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import MathlibExt.GraphTheory.HamiltonCyclePacking.BinomialTail
import MathlibExt.GraphTheory.HamiltonCyclePacking.Deviation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Quantiles of a binomial variable with logarithmic mean
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

/-- The cumulative binomial weight at `t` is the sum of the weights from zero through `t`. -/
theorem binC_eq_sum (m : ℕ) (p : ℝ) (t : ℕ) : binC m p t = ∑ i ∈ range (t + 1), binW m p i := by
  unfold binC
  rw [← sum_filter]
  have h1 : ({i ∈ range (m + 1) | i ≤ t} : Finset ℕ) = {i ∈ range (t + 1) | i ≤ m} := by
    ext i; simp only [mem_filter, mem_range]; omega
  rw [h1, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rfl
  · exact (binW_eq_zero (by omega) p).symm

/- One step of the weights. -/
private theorem binW_step {m i : ℕ} {p lam : ℝ} (h0 : 0 ≤ p) (h1 : p < 1)
    (hlam : m * p ≤ lam * (1 - p)) :
    binW m p (i + 1) * (i + 1) ≤ lam * binW m p i := by
  have hq : 0 < 1 - p := by linarith
  have hlam0 : 0 ≤ lam := by
    by_contra h
    push Not at h
    have h2 : lam * (1 - p) < 0 := mul_neg_of_neg_of_pos h hq
    have h3 : 0 ≤ (m : ℝ) * p := by positivity
    linarith
  rcases Nat.lt_or_ge i m with hi | hi
  · unfold binW
    have h2 : (m.choose (i + 1) : ℝ) * (i + 1) = m.choose i * (m - i) := by
      have := Nat.choose_succ_right_eq m i
      have h3 : ((m.choose (i + 1) * (i + 1) : ℕ) : ℝ) = ((m.choose i * (m - i) : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast [Nat.cast_sub hi.le] at h3
      exact h3
    have h3 : m - i = (m - (i + 1)) + 1 := by omega
    have h4 : (m : ℝ) - i ≤ m := by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith
    have h5 : 0 ≤ (1 - p) ^ (m - (i + 1)) := by positivity
    calc (m.choose (i + 1) : ℝ) * p ^ (i + 1) * (1 - p) ^ (m - (i + 1)) * (i + 1) =
        (m.choose (i + 1) * (i + 1)) * p ^ (i + 1) * (1 - p) ^ (m - (i + 1)) := by ring
      _ = m.choose i * p ^ i * (1 - p) ^ (m - (i + 1)) * ((m - i) * p) := by rw [h2]; ring
      _ ≤ m.choose i * p ^ i * (1 - p) ^ (m - (i + 1)) * (m * p) := by gcongr
      _ ≤ m.choose i * p ^ i * (1 - p) ^ (m - (i + 1)) * (lam * (1 - p)) := by gcongr
      _ = _ := by rw [h3, pow_succ]; ring
  · rw [binW_eq_zero (by omega), zero_mul]
    exact mul_nonneg hlam0 (binW_nonneg h0 h1.le i)

/- Many steps of the weights. -/
private theorem binW_steps {m : ℕ} {p lam : ℝ} (h0 : 0 ≤ p) (h1 : p < 1) (hlam0 : 0 ≤ lam)
    (hlam : m * p ≤ lam * (1 - p)) (i q : ℕ) :
    binW m p (i + q) ≤ lam ^ q / q.factorial * binW m p i := by
  have key : binW m p (i + q) * ((i + q).factorial / i.factorial) ≤ lam ^ q * binW m p i := by
    induction q with
    | zero => simp [Nat.cast_ne_zero.mpr i.factorial_ne_zero]
    | succ q ih =>
      have h2 := binW_step (i := i + q) h0 h1 hlam
      have h3 : (0 : ℝ) < i.factorial := by exact_mod_cast i.factorial_pos
      have h4 : (0 : ℝ) < (i + q).factorial := by exact_mod_cast (i + q).factorial_pos
      have h5 : ((i + (q + 1)).factorial : ℝ) = ((i + q : ℕ) + 1) * (i + q).factorial := by
        rw [← add_assoc, Nat.factorial_succ]; push_cast; ring
      rw [h5, ← add_assoc]
      calc binW m p (i + q + 1) * (((i + q : ℕ) + 1) * (i + q).factorial / i.factorial) =
          binW m p (i + q + 1) * ((i + q : ℕ) + 1) * ((i + q).factorial / i.factorial) := by ring
        _ ≤ lam * binW m p (i + q) * ((i + q).factorial / i.factorial) := by gcongr
        _ = lam * (binW m p (i + q) * ((i + q).factorial / i.factorial)) := by ring
        _ ≤ lam * (lam ^ q * binW m p i) := by gcongr
        _ = _ := by ring
  have h2 : (q.factorial : ℝ) ≤ (i + q).factorial / i.factorial := by
    rw [le_div_iff₀ (by exact_mod_cast i.factorial_pos)]
    have := Nat.le_of_dvd (i + q).factorial_pos (Nat.factorial_mul_factorial_dvd_factorial_add i q)
    have h3 : ((i.factorial * q.factorial : ℕ) : ℝ) ≤ (i + q).factorial := by exact_mod_cast this
    push_cast at h3; linarith
  have h3 : (0 : ℝ) < q.factorial := by exact_mod_cast q.factorial_pos
  rw [div_mul_eq_mul_div, le_div_iff₀ h3]
  refine le_trans ?_ key
  have := binW_nonneg h0 h1.le (m := m) (i + q)
  gcongr

/- The distribution function at two near points. -/
private theorem binC_ratio {m : ℕ} {p lam : ℝ} (h0 : 0 ≤ p) (h1 : p < 1)
    (hlam : m * p ≤ lam * (1 - p))
    {q : ℕ} (hq : (q : ℝ) ≤ lam) (j : ℕ) :
    binC m p (j + q) ≤ (q + 1) * (lam ^ q / q.factorial) * binC m p j := by
  have hlam0 : 0 ≤ lam := (Nat.cast_nonneg q).trans hq
  have hmono : ∀ i ≤ q, lam ^ i / i.factorial ≤ lam ^ q / q.factorial := by
    intro i hi
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
    clear hi
    induction k with
    | zero => simp
    | succ k ih =>
      have h2 : ((i + k : ℕ) : ℝ) ≤ lam := by
        refine le_trans ?_ hq; push_cast; linarith
      refine (ih h2).trans ?_
      have h3 : (0 : ℝ) < (i + k).factorial := by exact_mod_cast (i + k).factorial_pos
      rw [← add_assoc, Nat.factorial_succ, pow_succ]
      push_cast
      rw [div_le_div_iff₀ h3 (by positivity)]
      have h4 : ((i : ℝ) + k + 1) ≤ lam := by push_cast at hq; linarith
      calc lam ^ (i + k) * (((i : ℝ) + k + 1) * (i + k).factorial) ≤
          lam ^ (i + k) * (lam * (i + k).factorial) := by gcongr
        _ = _ := by ring
  have hF : 0 ≤ lam ^ q / q.factorial := by positivity
  have hb : ∀ i, 0 ≤ binW m p i := binW_nonneg h0 h1.le
  rw [binC_eq_sum, binC_eq_sum, show j + q + 1 = q + (j + 1) by ring, sum_range_add]
  have h2 : ∑ i ∈ range q, binW m p i ≤ q * (lam ^ q / q.factorial) * binW m p 0 := by
    calc ∑ i ∈ range q, binW m p i ≤ ∑ _i ∈ range q, lam ^ q / q.factorial * binW m p 0 := by
          refine sum_le_sum fun i hi => ?_
          have h3 := binW_steps h0 h1 hlam0 hlam 0 i
          rw [zero_add] at h3
          refine h3.trans ?_
          have := hmono i (mem_range.mp hi).le
          have := hb 0
          gcongr
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  have h3 : ∑ i ∈ range (j + 1), binW m p (q + i) ≤
      lam ^ q / q.factorial * ∑ i ∈ range (j + 1), binW m p i := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [add_comm q i]; exact binW_steps h0 h1 hlam0 hlam i q
  have h4 : binW m p 0 ≤ ∑ i ∈ range (j + 1), binW m p i :=
    single_le_sum (f := fun i => binW m p i) (fun i _ => hb i) (mem_range.mpr (Nat.succ_pos j))
  have h5 : q * (lam ^ q / q.factorial) * binW m p 0 ≤
      q * (lam ^ q / q.factorial) * ∑ i ∈ range (j + 1), binW m p i := by gcongr
  linarith

open Classical in
/-- The cumulative weight `binC m p j` is the product weight of selecting at most `j` elements from
`m`. -/
theorem binC_eq_pr (m : ℕ) (p : ℝ) (j : ℕ) : binC m p j = pr (range m) p fun S => #S ≤ j := by
  let g : ℕ → ℝ := fun i => if i ≤ j then 1 else 0
  have h3 := ex_card_eq (range m) p g
  rw [card_range] at h3
  calc binC m p j = ∑ i ∈ range (m + 1), binW m p i * g i := by
        unfold binC
        refine sum_congr rfl fun i _ => ?_
        simp only [g]
        split_ifs <;> simp
    _ = ex (range m) p (fun S => g #S) := h3.symm
    _ = pr (range m) p fun S => #S ≤ j := by
        rw [pr_eq_ex]
        refine ex_congr fun S _ => ?_
        simp only [g]
        congr

/- The lower tail. -/
private theorem binC_lower {m j : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    binC m p j ≤ Real.exp (-(399 / 400 * (m * p)) + 6 * j) := by
  classical
  rw [binC_eq_pr, pr_eq_ex]
  refine (ex_mono h0 h1
    (g := fun S => Real.exp (6 * j) * Real.exp (-6 * #(S ∩ range m))) fun S hS => ?_).trans ?_
  · rw [inter_eq_left.mpr hS, ← Real.exp_add]
    split_ifs with h
    · refine Real.one_le_exp ?_
      have : (#S : ℝ) ≤ j := by exact_mod_cast h
      linarith
    · exact (Real.exp_pos _).le
  rw [ex_const_mul, ex_exp_card, inter_self, card_range, add_comm (-_), Real.exp_add]
  gcongr
  have h4 : Real.exp (-6) ≤ 1 / 400 := by
    have h5 : (2.718 : ℝ) ^ 6 ≤ Real.exp 1 ^ 6 := by
      gcongr; have := Real.exp_one_gt_d9; linarith
    rw [← Real.exp_nat_mul] at h5
    norm_num at h5
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num
    linarith
  have h5 : 0 ≤ 1 + p * (Real.exp (-6) - 1) := by
    have := Real.exp_pos (-6)
    nlinarith
  calc (1 + p * (Real.exp (-6) - 1)) ^ m ≤ Real.exp (p * (Real.exp (-6) - 1)) ^ m := by
        gcongr; linarith [Real.add_one_le_exp (p * (Real.exp (-6) - 1))]
    _ = Real.exp (m * (p * (Real.exp (-6) - 1))) := by rw [← Real.exp_nat_mul]
    _ ≤ _ := by
        refine Real.exp_le_exp.mpr ?_
        have h6 : 0 ≤ (m : ℝ) * p := by positivity
        nlinarith

/- The median. -/
private theorem binC_median {m j : ℕ} {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) (hm : 4 ≤ m * p)
    (hj : m * p + 4 * √(m * p) ≤ j) : 1 / 2 ≤ binC m p j := by
  classical
  have hM : (0 : ℝ) < m * p := by linarith
  have hs : 4 * √(m * p) ≤ 2 * (m * p) := by
    have h2 : √(m * p) * √(m * p) = m * p := Real.mul_self_sqrt hM.le
    have h3 : 2 ≤ √(m * p) := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith
  have h2 := pr_card_deviation (E := range m) (T := range m) Subset.rfl h0.le h1 hM
    (by rw [card_range, mul_comm]) (by positivity : 0 < 4 * √(m * p)) hs
  have h3 : (4 * √(m * p)) ^ 2 / (4 * (m * p)) = 4 := by
    rw [mul_pow, Real.sq_sqrt hM.le]
    obtain ⟨M, hMe⟩ : ∃ M, M = m * p := ⟨_, rfl⟩
    rw [← hMe] at hM ⊢
    field_simp
  rw [h3] at h2
  have h4 : pr (range m) p (fun S => ¬ #S ≤ j) ≤ 1 / 2 := by
    refine (pr_mono h0.le h1 fun S hS h => ?_).trans (h2.trans ?_)
    · rw [inter_eq_left.mpr hS, card_range]
      have h5 : (j : ℝ) < #S := by exact_mod_cast not_le.mp h
      exact le_abs.mpr (.inl (by linarith))
    · have h5 : Real.exp (-4) ≤ 1 / 4 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        have := Real.add_one_le_exp (4 : ℝ)
        norm_num; linarith
      linarith
  rw [pr_not] at h4
  rw [binC_eq_pr]; linarith

/- Near points have similar tails. -/
private theorem binC_near (K κ : ℝ) (hK : 1 ≤ K) (hκ : 0 < κ) : ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 / 2 ∧
    ∀ᶠ l : ℝ in Filter.atTop, ∀ (m q j : ℕ) (p : ℝ), 0 ≤ p → p ≤ 1 / 2 → 1 / 2 * l ≤ m * p →
      m * p ≤ K * l → (q : ℝ) ≤ μ * l → binC m p (j + q) ≤ Real.exp (κ * l) * binC m p j := by
  obtain ⟨y, hy⟩ : ∃ y, y = min 1 (κ / (8 * K)) := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; positivity
  have hy1 : y ≤ 1 := by rw [hy]; exact min_le_left _ _
  have hy2 : y * (2 * K) ≤ κ / 4 := by
    have : y ≤ κ / (8 * K) := by rw [hy]; exact min_le_right _ _
    calc y * (2 * K) ≤ κ / (8 * K) * (2 * K) := by gcongr
      _ = κ / 4 := by field_simp; norm_num
  have hly : 0 ≤ Real.log (1 / y) := Real.log_nonneg (by rw [le_div_iff₀ hy0]; linarith)
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = min (1 / 2) (κ / (4 * (Real.log (1 / y) + 1))) := ⟨_, rfl⟩
  have hμ0 : 0 < μ := by rw [hμ]; positivity
  have hμ1 : μ ≤ 1 / 2 := by rw [hμ]; exact min_le_left _ _
  have hμ2 : μ * Real.log (1 / y) ≤ κ / 4 := by
    have h1 : μ ≤ κ / (4 * (Real.log (1 / y) + 1)) := by rw [hμ]; exact min_le_right _ _
    calc μ * Real.log (1 / y) ≤ κ / (4 * (Real.log (1 / y) + 1)) * (Real.log (1 / y) + 1) := by
          gcongr; linarith
      _ = κ / 4 := by field_simp
  refine ⟨μ, hμ0, hμ1, ?_⟩
  have hexp : ∀ᶠ l : ℝ in Filter.atTop, l + 1 ≤ Real.exp (κ / 4 * l) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (Filter.Tendsto.const_mul_atTop (show 0 < κ / 4 by positivity) Filter.tendsto_id)
    have h2 := h1.eventually (gt_mem_nhds (show (0 : ℝ) < κ / 8 by positivity))
    filter_upwards [h2, Filter.eventually_ge_atTop 1] with l h3 h4
    simp only [Function.comp_apply, id, pow_one] at h3
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)] at h3
    have h5 : κ / 8 * (2 * l) < κ / 8 * Real.exp (κ / 4 * l) := by linarith
    have h6 := lt_of_mul_lt_mul_left h5 (by positivity)
    linarith
  filter_upwards [hexp, Filter.eventually_ge_atTop 1] with l h1 h2 m q j p p0 p1 hm1 hm2 hq
  have hl0 : 0 < l := by linarith
  have hmp : 0 ≤ (m : ℝ) * p := by positivity
  have hq1 : (q : ℝ) ≤ 2 * (m * p) := by
    have : μ * l ≤ 1 / 2 * l := by gcongr
    linarith
  refine (binC_ratio p0 (by linarith) (lam := 2 * (m * p)) (by nlinarith) hq1 j).trans ?_
  have hC : 0 ≤ binC m p j := binC_mono_nonneg p0 (by linarith) j
  gcongr
  have h3 : (2 * (m * p)) ^ q / q.factorial ≤ Real.exp (κ / 4 * l) * Real.exp (κ / 4 * l) := by
    have h4 := Real.pow_div_factorial_le_exp (y * (2 * (m * p))) (by positivity) q
    have h5 : (2 * (m * p)) ^ q / q.factorial =
        (1 / y) ^ q * ((y * (2 * (m * p))) ^ q / q.factorial) := by
      rw [mul_pow y, one_div, inv_pow]; field_simp
    rw [h5]
    gcongr
    · rw [show (1 / y) ^ q = Real.exp (q * Real.log (1 / y)) by
        rw [Real.exp_nat_mul, Real.exp_log (by positivity)]]
      refine Real.exp_le_exp.mpr ?_
      calc (q : ℝ) * Real.log (1 / y) ≤ μ * l * Real.log (1 / y) := by gcongr
        _ = μ * Real.log (1 / y) * l := by ring
        _ ≤ _ := by gcongr
    · refine h4.trans (Real.exp_le_exp.mpr ?_)
      calc y * (2 * (m * p)) ≤ y * (2 * (K * l)) := by gcongr
        _ = y * (2 * K) * l := by ring
        _ ≤ _ := by gcongr
  have h4 : (q : ℝ) + 1 ≤ Real.exp (κ / 4 * l) := by
    refine le_trans ?_ h1
    have : μ * l ≤ 1 * l := by gcongr; linarith
    linarith
  calc ((q : ℝ) + 1) * ((2 * (m * p)) ^ q / q.factorial) ≤
      Real.exp (κ / 4 * l) * (Real.exp (κ / 4 * l) * Real.exp (κ / 4 * l)) := by gcongr
    _ = Real.exp (3 * (κ / 4 * l)) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)

/-- For fixed `K ≥ 1`, large `l`, `0 < p ≤ 1 / 2` and `177l / 200 ≤ mp ≤ Kl`, there are lower-tail
cutoffs uniformly below the mean, separated by a positive multiple of `l`, with cumulative weights
at the lower and upper cutoffs respectively at least `exp (-15l / 16)` and at most `exp (-7l / 8)`.
-/
theorem exists_log_quantiles (K : ℝ) (hK : 1 ≤ K) : ∃ m₀ ε₀ : ℝ, 0 < m₀ ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧
    ∀ᶠ l : ℝ in Filter.atTop, ∀ (m : ℕ) (p : ℝ), 0 < p → p ≤ 1 / 2 → 177 / 200 * l ≤ m * p →
      m * p ≤ K * l → ∃ T₂ t₀ : ℕ, binC m p T₂ ≤ Real.exp (-(7 / 8 * l)) ∧
        Real.exp (-(15 / 16 * l)) ≤ binC m p t₀ ∧ (t₀ : ℝ) + m₀ * l ≤ T₂ ∧
        (T₂ : ℝ) ≤ (1 - ε₀) * (m * p) := by
  have hK0 : 0 < K := by linarith
  obtain ⟨μ₁, hμ₁, hμ₁', h1⟩ := binC_near K (1 / 16) hK (by norm_num)
  obtain ⟨μ₂, hμ₂, hμ₂', h2⟩ := binC_near K (1 / 2) hK (by norm_num)
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, m₀ = min (1 / 4000) (μ₁ / 2) := ⟨_, rfl⟩
  have hm₀0 : 0 < m₀ := by rw [hm₀]; positivity
  have hm₀1 : m₀ ≤ 1 / 4000 := by rw [hm₀]; exact min_le_left _ _
  have hm₀2 : m₀ ≤ μ₁ / 2 := by rw [hm₀]; exact min_le_right _ _
  obtain ⟨ε₀, hε₀⟩ : ∃ ε₀, ε₀ = min (1 / 2) (μ₂ / (4 * K)) := ⟨_, rfl⟩
  have hε₀0 : 0 < ε₀ := by rw [hε₀]; positivity
  have hε₀1 : ε₀ ≤ 1 / 2 := by rw [hε₀]; exact min_le_left _ _
  have hε₀2 : ε₀ * K ≤ μ₂ / 4 := by
    have : ε₀ ≤ μ₂ / (4 * K) := by rw [hε₀]; exact min_le_right _ _
    calc ε₀ * K ≤ μ₂ / (4 * K) * K := by gcongr
      _ = μ₂ / 4 := by field_simp
  refine ⟨m₀, ε₀, hm₀0, hε₀0, hε₀1, ?_⟩
  filter_upwards [h1, h2, Filter.eventually_ge_atTop (10 ^ 5), Filter.eventually_ge_atTop (2 / m₀),
    Filter.eventually_ge_atTop (64 * K / μ₂ ^ 2 * 4), Filter.eventually_ge_atTop (16 / μ₂)]
    with l h3 h4 l1 l2 l3 l4 m p p0 p1 hm1 hm2
  have hl0 : 0 < l := by linarith
  have hmp0 : 0 < (m : ℝ) * p := by linarith
  have hm : (l : ℝ) < m := by nlinarith
  -- the largest point with a small tail
  have hq : ∃ q : ℕ, m₀ * l + 1 ≤ q ∧ (q : ℝ) ≤ 2 * (m₀ * l) := by
    refine ⟨⌈m₀ * l + 1⌉₊, Nat.le_ceil _, ?_⟩
    have := Nat.ceil_lt_add_one (show 0 ≤ m₀ * l + 1 by positivity)
    rw [div_le_iff₀ hm₀0] at l2
    linarith
  obtain ⟨q, hq1, hq2⟩ := hq
  have hsmall : binC m p q ≤ Real.exp (-(7 / 8 * l)) := by
    refine (binC_lower p0.le (by linarith)).trans (Real.exp_le_exp.mpr ?_)
    have : 2 * (m₀ * l) ≤ 1 / 2000 * l := by nlinarith
    linarith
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
    have h6 : (q : ℝ) ≤ m := by nlinarith
    exact_mod_cast h6
  refine ⟨T, T + 1 - q, hT1, ?_, ?_, ?_⟩
  · have h5 := h3 m q (T + 1 - q) p p0.le p1 (by linarith) hm2 (by nlinarith)
    rw [Nat.sub_add_cancel (by omega)] at h5
    have h6 := (not_le.mp hT2).trans_le h5
    have h7 : Real.exp (-(15 / 16 * l)) = Real.exp (-(1 / 16 * l)) * Real.exp (-(7 / 8 * l)) := by
      rw [← Real.exp_add]; ring_nf
    rw [h7]
    calc Real.exp (-(1 / 16 * l)) * Real.exp (-(7 / 8 * l)) ≤
        Real.exp (-(1 / 16 * l)) * (Real.exp (1 / 16 * l) * binC m p (T + 1 - q)) := by gcongr
      _ = Real.exp (-(1 / 16 * l)) * Real.exp (1 / 16 * l) * binC m p (T + 1 - q) := by ring
      _ = binC m p (T + 1 - q) := by rw [← Real.exp_add]; simp
  · rw [Nat.cast_sub (by omega)]; push_cast; linarith
  · -- the point lies below the mean
    by_contra hno
    push Not at hno
    obtain ⟨j, hj1, hj2⟩ : ∃ j : ℕ, m * p + 4 * √(m * p) ≤ j ∧ (j : ℝ) ≤ m * p + 4 * √(m * p) + 1 :=
      ⟨⌈m * p + 4 * √(m * p)⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
    have hmed := binC_median p0 (by linarith) (by linarith) hj1
    have hTj : T ≤ j := by
      by_contra h5
      push Not at h5
      have h6 := binC_mono (m := m) p0.le (by linarith) h5.le
      have h7 : Real.exp (-(7 / 8 * l)) < 1 / 2 := by
        have h8 : Real.exp (-(7 / 8 * l)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
        have h9 := Real.exp_neg_one_lt_d9
        linarith
      linarith
    have h5 := h4 m (j - T) T p p0.le p1 (by linarith) hm2 (by
      rw [Nat.cast_sub hTj]
      have h6 : √(m * p) ≤ μ₂ / 16 * l := by
        rw [Real.sqrt_le_left (by positivity)]
        refine hm2.trans ?_
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at l3
        have h7 : K * l * 256 ≤ l * μ₂ ^ 2 * l := by nlinarith
        nlinarith
      have h7 : ε₀ * (m * p) ≤ μ₂ / 4 * l := by
        calc ε₀ * (m * p) ≤ ε₀ * (K * l) := by gcongr
          _ = ε₀ * K * l := by ring
          _ ≤ _ := by gcongr
      rw [div_le_iff₀ hμ₂] at l4
      linarith)
    rw [Nat.add_sub_cancel' hTj] at h5
    have h6 : (1 / 2 : ℝ) ≤ Real.exp (1 / 2 * l) * Real.exp (-(7 / 8 * l)) :=
      hmed.trans (h5.trans (by gcongr))
    rw [← Real.exp_add] at h6
    have h7 : Real.exp (1 / 2 * l + -(7 / 8 * l)) ≤ Real.exp (-1) :=
      Real.exp_le_exp.mpr (by linarith)
    have h9 := Real.exp_neg_one_lt_d9
    linarith

end MathlibExt.GraphTheory.HamiltonCyclePacking
