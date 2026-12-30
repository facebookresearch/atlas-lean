/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.BinomialLaw
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

import MathlibExt.GraphTheory.HamiltonCyclePacking.BinomialTail
import MathlibExt.GraphTheory.HamiltonCyclePacking.Gap
import MathlibExt.GraphTheory.HamiltonCyclePacking.SparseCore
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# The two smallest degrees of a random graph of any density
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

private theorem binW_symm {m i : ℕ} (hi : i ≤ m) (p : ℝ) : binW m p i = binW m (1 - p) (m - i) := by
  unfold binW
  rw [Nat.choose_symm hi, sub_sub_cancel, Nat.sub_sub_self hi]
  ring

/-- For `0 ≤ p ≤ 1`, `M ≥ min (pm) ((1 - p)m)` and `0 < s ≤ 2M`, the binomial mass at distance at
least `s` from `pm` is at most `2 exp (-s² / (4M))`. -/
theorem sum_binW_deviation_general {m : ℕ} {p M s : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hM0 : 0 < M)
    (hM : p * m ≤ M ∨ (1 - p) * m ≤ M) (hs0 : 0 < s) (hs : s ≤ 2 * M) :
    ∑ i ∈ range (m + 1), (if s ≤ |(i : ℝ) - p * m| then binW m p i else 0) ≤
      2 * Real.exp (-(s ^ 2 / (4 * M))) := by
  rcases hM with hM | hM
  · exact sum_binW_deviation h0 h1 hM0 hM hs0 hs
  · refine le_trans (le_of_eq ?_) (sum_binW_deviation (m := m) (p := 1 - p) (by linarith)
      (by linarith) hM0 hM hs0 hs)
    rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ m := by rw [mem_range] at hi; omega
    have h2 : m + 1 - 1 - i = m - i := by omega
    have h3 : (((m - i : ℕ) : ℝ)) - p * m = -((i : ℝ) - (1 - p) * m) := by
      rw [Nat.cast_sub hi']; ring
    rw [h2, binW_symm (Nat.sub_le m i), Nat.sub_sub_self hi', h3, abs_neg]

/- The weights grow slowly near the mean. -/
private theorem binW_succ_le_mul_general {m s : ℕ} {p κ y : ℝ} (h0 : 0 ≤ p) (h1 : p < 1)
    (hκ0 : 0 ≤ κ)
    (hκ : κ ≤ 1 / 4) (hy : y ≤ κ * ((m + 1) * p)) (hy' : y ≤ κ * ((m + 1) * (1 - p)))
    (hs : (m + 1) * p - y ≤ (s : ℝ) + 1) :
    binW m p (s + 1) ≤ (1 + 4 * κ) * binW m p s := by
  have hw := binW_nonneg h0 h1.le (m := m) s
  rcases Nat.lt_or_ge s m with hsm | hsm
  · have h2 := binW_succ hsm p
    have hq : 0 < 1 - p := by linarith
    have h3 : 0 < ((s : ℝ) + 1) * (1 - p) := mul_pos (by positivity) hq
    have h4 : ((m : ℝ) - s) * p ≤ (1 + 4 * κ) * ((s + 1) * (1 - p)) := by
      have e0 : 0 ≤ ((m : ℝ) + 1) * p * (1 - p) := by positivity
      have e1 : ((m : ℝ) - s) * p ≤ (1 + κ) * (((m : ℝ) + 1) * p * (1 - p)) := by
        have h5 : ((m : ℝ) - s) ≤ (1 + κ) * ((m + 1) * (1 - p)) := by linarith
        calc ((m : ℝ) - s) * p ≤ (1 + κ) * ((m + 1) * (1 - p)) * p := by gcongr
          _ = _ := by ring
      have e2 : (1 - κ) * (((m : ℝ) + 1) * p * (1 - p)) ≤ (s + 1) * (1 - p) := by
        have h5 : (1 - κ) * ((m + 1) * p) ≤ (s : ℝ) + 1 := by linarith
        calc (1 - κ) * (((m : ℝ) + 1) * p * (1 - p)) = (1 - κ) * ((m + 1) * p) * (1 - p) := by ring
          _ ≤ _ := by gcongr
      have e3 : 1 + κ ≤ (1 + 4 * κ) * (1 - κ) := by nlinarith
      calc ((m : ℝ) - s) * p ≤ (1 + κ) * (((m : ℝ) + 1) * p * (1 - p)) := e1
        _ ≤ (1 + 4 * κ) * (1 - κ) * (((m : ℝ) + 1) * p * (1 - p)) := by gcongr
        _ = (1 + 4 * κ) * ((1 - κ) * (((m : ℝ) + 1) * p * (1 - p))) := by ring
        _ ≤ _ := by gcongr
    have h5 := mul_le_mul_of_nonneg_left h4 hw
    rw [← h2] at h5
    have h6 : binW m p s * ((1 + 4 * κ) * ((s + 1) * (1 - p))) =
        (1 + 4 * κ) * binW m p s * ((s + 1) * (1 - p)) := by ring
    rw [h6] at h5
    exact le_of_mul_le_mul_right h5 h3
  · rw [binW_eq_zero (by omega)]
    positivity

private theorem binW_add_le_general {m s j : ℕ} {p κ y : ℝ} (h0 : 0 ≤ p) (h1 : p < 1) (hκ0 : 0 ≤ κ)
    (hκ : κ ≤ 1 / 4) (hy : y ≤ κ * ((m + 1) * p)) (hy' : y ≤ κ * ((m + 1) * (1 - p)))
    (hs : (m + 1) * p - y ≤ (s : ℝ) + 1) (hj : 4 * κ * j ≤ 1) :
    binW m p (s + j) ≤ 3 * binW m p s := by
  have hw := binW_nonneg h0 h1.le (m := m) s
  have h1' : ∀ i : ℕ, binW m p (s + i) ≤ (1 + 4 * κ) ^ i * binW m p s := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have hi : (0 : ℝ) ≤ i := by positivity
      have h2 := binW_succ_le_mul_general (m := m) (s := s + i) h0 h1 hκ0 hκ hy hy'
        (by push_cast; linarith)
      rw [← add_assoc]
      calc _ ≤ _ := h2
        _ ≤ (1 + 4 * κ) * ((1 + 4 * κ) ^ i * binW m p s) := by gcongr
        _ = _ := by ring
  have h2 : (1 + 4 * κ) ^ j ≤ 3 := by
    calc (1 + 4 * κ) ^ j ≤ Real.exp (4 * κ) ^ j := by
          gcongr; have := Real.add_one_le_exp (4 * κ); linarith
      _ = Real.exp (4 * κ * j) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hj
      _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  exact (h1' j).trans (by gcongr)

/- The threshold. At the value `t` the expected number of vertices of degree at most `t` is about
`ω`, and a single value near `t` carries only a small part of it. -/
private theorem exists_threshold_general {m g J : ℕ} {p ω s κ M : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 4) (hM0 : 0 < M) (hM : p * m ≤ M ∨ (1 - p) * m ≤ M)
    (hω : 1 ≤ ω) (hs0 : 0 < s) (hs1 : s ≤ 2 * M)
    (hexp : ((m : ℝ) + 2) * (2 * Real.exp (-(s ^ 2 / (4 * M)))) < 1)
    (hκd : s + 3 + J ≤ κ * ((m + 1) * p)) (hκd' : s + 3 + J ≤ κ * ((m + 1) * (1 - p)))
      (hJ1 : 1 ≤ J) (hJ : 4 * κ * J ≤ 1)
    (hg : 4 * κ * (g + 1) ≤ 1) (hsum : 3 * ω * (g + s + 3) + 1 < m + 2) :
    ∃ t : ℕ, ω ≤ (m + 2) * binC m p t ∧ (m + 2) * binC m p t ≤ 3 * ω ∧
      (t : ℝ) + g ≤ (m + 1) * p ∧ (m + 2) * binW m p (t + g) ≤ 9 * ω / J := by
  classical
  set d := ((m : ℝ) + 1) * p with hd
  have hd0 : 0 < d := by positivity
  have hm2 : (0 : ℝ) < m + 2 := by positivity
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ1
  have htail := sum_binW_deviation_general (m := m) (M := M) hp0.le hp1.le hM0 hM hs0 hs1
  have hdev : (m + 2) * (2 * Real.exp (-(s ^ 2 / (4 * M)))) < 1 := hexp
  have hκ1 : κ * d ≤ d := by nlinarith
  have hex : ∃ t : ℕ, ω ≤ (m + 2) * binC m p t := by
    refine ⟨m, ?_⟩
    rw [binC_self]
    have : (0 : ℝ) ≤ g := by positivity
    nlinarith
  obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, ω ≤ (m + 2) * binC m p t ∧
      ∀ t' < t, (m + 2) * binC m p t' < ω :=
    ⟨Nat.find hex, Nat.find_spec hex, fun t' h => not_le.mp (Nat.find_min hex h)⟩
  -- the threshold is not far below the mean
  have hlow : d - s - 2 < t := by
    by_contra hno
    push Not at hno
    have h1 : binC m p t ≤ 2 * Real.exp (-(s ^ 2 / (4 * M))) := by
      refine le_trans (sum_le_sum fun i _ => ?_) htail
      have hw := binW_nonneg hp0.le hp1.le (m := m) i
      by_cases hi : i ≤ t
      · have hi' : (i : ℝ) ≤ t := by exact_mod_cast hi
        have h2 : s ≤ |(i : ℝ) - p * m| := by
          refine le_abs.mpr (.inr ?_)
          have : p * m = d - p := by rw [hd]; ring
          linarith
        rw [ite_eq_left hi, ite_eq_left h2]
      · rw [ite_eq_right hi]; split_ifs <;> [exact hw; exact le_rfl]
    have h2 := mul_le_mul_of_nonneg_left h1 hm2.le
    linarith
  have ht0 : 0 < t := by
    have : (0 : ℝ) < t := by linarith
    exact_mod_cast this
  obtain ⟨T, rfl⟩ : ∃ T, t = T + 1 := ⟨t - 1, by omega⟩
  have hT := ht2 T (Nat.lt_succ_self T)
  push_cast at hlow
  have hT1 : d - (s + 3 + J) ≤ (T : ℝ) + 1 := by linarith
  have hwT : (m + 2) * binW m p T < ω :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (binW_le_binC hp0.le hp1.le T) hm2.le) hT
  have hwT0 := binW_nonneg hp0.le hp1.le (m := m) T
  refine ⟨T + 1, ht1, ?_, ?_, ?_⟩
  · rw [binC_succ]
    have h1 := binW_succ_le_mul_general (m := m) (s := T) hp0.le hp1 hκ0.le hκ hκd hκd' hT1
    have h2 : (1 + 4 * κ) * binW m p T ≤ 2 * binW m p T := by gcongr; linarith
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hm2.le
    rw [mul_add]
    linarith
  · by_contra hno
    push Not at hno
    push_cast at hno
    have hbig : ∀ i, T ≤ i → binW m p i ≤ 3 * binW m p T := by
      intro i hi
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
      rcases Nat.lt_or_ge (g + 1) j with hj | hj
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj.le
        have h1 : ∀ k : ℕ, binW m p (T + (g + 1 + k)) ≤ binW m p (T + (g + 1)) := by
          intro k
          induction k with
          | zero => exact le_rfl
          | succ k ih =>
            refine le_trans ?_ ih
            have h2 := binW_succ_le (m := m) (s := T + (g + 1 + k)) hp0.le hp1 (by
              push_cast; have : (0 : ℝ) ≤ k := by positivity
              linarith)
            exact h2
        refine (h1 k).trans (binW_add_le_general hp0.le hp1 hκ0.le hκ hκd hκd' hT1 ?_)
        push_cast; exact hg
      · refine binW_add_le_general hp0.le hp1 hκ0.le hκ hκd hκd' hT1 (le_trans ?_ hg)
        have : (j : ℝ) ≤ g + 1 := by exact_mod_cast hj
        gcongr
    have htot : (1 : ℝ) ≤ binC m p T + (∑ i ∈ Icc (T + 1) ⌊d + s + 1⌋₊, 3 * binW m p T) +
        2 * Real.exp (-(s ^ 2 / (4 * M))) := by
      refine le_trans (sum_binW m p).symm.le ?_
      have h1 : ∑ i ∈ range (m + 1), binW m p i ≤ ∑ i ∈ range (m + 1),
          ((if i ≤ T then binW m p i else 0) +
            (if i ∈ Icc (T + 1) ⌊d + s + 1⌋₊ then 3 * binW m p T else 0) +
              if s ≤ |(i : ℝ) - p * m| then binW m p i else 0) := by
        refine sum_le_sum fun i _ => ?_
        have hw := binW_nonneg hp0.le hp1.le (m := m) i
        have e1 : (0 : ℝ) ≤ if i ≤ T then binW m p i else 0 := by
          split_ifs <;> [exact hw; exact le_rfl]
        have e2 : (0 : ℝ) ≤ if i ∈ Icc (T + 1) ⌊d + s + 1⌋₊ then 3 * binW m p T else 0 := by
          split_ifs <;> [positivity; exact le_rfl]
        have e3 : (0 : ℝ) ≤ if s ≤ |(i : ℝ) - p * m| then binW m p i else 0 := by
          split_ifs <;> [exact hw; exact le_rfl]
        by_cases hi : i ≤ T
        · rw [ite_eq_left hi]; linarith
        · by_cases hi2 : i ∈ Icc (T + 1) ⌊d + s + 1⌋₊
          · rw [ite_eq_left hi2]; have := hbig i (by omega); linarith
          · have hi3 : ⌊d + s + 1⌋₊ < i := by
              rw [mem_Icc, not_and_or] at hi2
              omega
            have hi4 : d + s + 1 < i := (Nat.floor_lt (by positivity)).mp hi3
            have h2 : s ≤ |(i : ℝ) - p * m| := by
              refine le_abs.mpr (.inl ?_)
              have : p * m = d - p := by rw [hd]; ring
              linarith
            rw [ite_eq_left h2]
            linarith
      refine h1.trans ?_
      rw [sum_add_distrib, sum_add_distrib]
      refine add_le_add (add_le_add le_rfl ?_) htail
      rw [← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg (fun i hi => (mem_filter.mp hi).2) fun _ _ _ => ?_
      positivity
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul] at htot
    have hcount : ((⌊d + s + 1⌋₊ + 1 - (T + 1) : ℕ) : ℝ) ≤ g + s + 2 := by
      have h1 : (⌊d + s + 1⌋₊ : ℝ) ≤ d + s + 1 := Nat.floor_le (by positivity)
      rcases Nat.lt_or_ge ⌊d + s + 1⌋₊ T with h2 | h2
      · have h3 : ⌊d + s + 1⌋₊ + 1 - (T + 1) = 0 := by omega
        rw [h3, Nat.cast_zero]
        positivity
      · have h3 : ⌊d + s + 1⌋₊ + 1 - (T + 1) = ⌊d + s + 1⌋₊ - T := by omega
        rw [h3, Nat.cast_sub h2]
        linarith
    have h1 := mul_le_mul_of_nonneg_left htot hm2.le
    have h2 : ((⌊d + s + 1⌋₊ + 1 - (T + 1) : ℕ) : ℝ) * (3 * ((m + 2) * binW m p T)) ≤
        (g + s + 2) * (3 * ω) := by
      gcongr
    have hg0 : (0 : ℝ) ≤ g := by positivity
    nlinarith
  · have h1 := binW_add_le_general (m := m) (s := T) (j := g + 1) hp0.le hp1 hκ0.le hκ hκd hκd' hT1
      (by push_cast; exact hg)
    have h2 : J * binW m p T ≤ 3 * binC m p T := by
      have hJT : J ≤ T + 1 := by
        have : (J : ℝ) ≤ T + 1 := by linarith
        exact_mod_cast this
      have h3 := sum_binW_le_binC (m := m) (t := T) hp0.le hp1.le J hJT
      have h4 : ∑ _j ∈ range J, binW m p T ≤ ∑ j ∈ range J, 3 * binW m p (T - j) := by
        refine sum_le_sum fun j hj => ?_
        have hj' := mem_range.mp hj
        have h5 := binW_add_le_general (m := m) (s := T - j) (j := j)
          hp0.le hp1 hκ0.le hκ hκd hκd' (by
          have h6 : j ≤ T := by omega
          have h7 : (j : ℝ) ≤ J := by exact_mod_cast hj'.le
          rw [Nat.cast_sub h6]
          linarith) (le_trans (by
            have h7 : (j : ℝ) ≤ J := by exact_mod_cast hj'.le
            gcongr) hJ)
        rwa [Nat.sub_add_cancel (by omega)] at h5
      rw [sum_const, card_range, nsmul_eq_mul, ← mul_sum] at h4
      linarith
    rw [show T + 1 + g = T + (g + 1) by omega, le_div_iff₀ hJ0]
    have h3 := mul_le_mul_of_nonneg_left h2 hm2.le
    have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (m + 2 : ℝ) * J by positivity)
    nlinarith

/- Probability that no vertex has small degree. -/
private theorem pr_no_small_general {n t : ℕ} {p ω θ : ℝ} (hn : 1 ≤ n) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hω : 0 < ω) (hθ : θ ≤ 1 / 2) (hA : ω ≤ (n + 1) * binC (n - 1) p t)
    (hb : binW (n - 1) p t ≤ θ * binC (n - 1) p t) :
    pr (completeBoard (n + 1)) p (fun S => ∀ v, t < #{x | s(v, x) ∈ S}) ≤ 2 / ω + θ ^ 2 := by
  classical
  set m := n - 1 with hm
  set C := binC m p t with hC
  set b := binW m p t with hbdef
  set E := completeBoard (n + 1)
  have hq : 0 ≤ 1 - p := by linarith
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hC0 : 0 < C := by
    by_contra hno
    push Not at hno
    have := mul_nonpos_of_nonneg_of_nonpos hn1.le hno
    linarith
  have hb0 : 0 ≤ b := binW_nonneg hp0 hp1 _
  have hθ0 : 0 ≤ θ := by
    by_contra hno
    push Not at hno
    have := mul_neg_of_neg_of_pos hno hC0
    linarith
  have hw := fun i => binW_nonneg hp0 hp1 (m := m) i
  -- the probability of a small degree
  let P : Fin (n + 1) → Finset (Sym2 (Fin (n + 1))) → Prop := fun v S => #{x | s(v, x) ∈ S} ≤ t
  have hC' : ∑ i ∈ range (m + 1), (if i + 1 ≤ t then binW m p i else 0) = C - b := by
    have h1 : ∑ i ∈ range (m + 1), (if i ≤ t then binW m p i else 0) = C := by
      rw [hC]; unfold binC; congr!
    have h2 : ∑ i ∈ range (m + 1), (if i = t then binW m p i else 0) = b := by
      rw [sum_ite_eq' (range (m + 1)) t fun i => binW m p i]
      split_ifs with h
      · rfl
      · rw [hbdef, binW_eq_zero (by rw [mem_range] at h; omega)]
    rw [← h1, ← h2, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases h3 : i + 1 ≤ t
    · rw [ite_eq_left h3, ite_eq_left (by omega), ite_eq_right (by omega), sub_zero]
    · by_cases h4 : i = t
      · rw [ite_eq_right h3, ite_eq_left (by omega), ite_eq_left h4, sub_self]
      · rw [ite_eq_right h3, ite_eq_right (by omega), ite_eq_right h4, sub_self]
  have hCe : ∑ i ∈ range (m + 1), (if i ≤ t then binW m p i else 0) = C := by
    rw [hC]; unfold binC; congr!
  have hsingle : ∀ (R : ℕ → Prop) [DecidablePred R], ∑ i ∈ range (m + 1),
      binW m p i * ∑ j ∈ range (m + 1),
      binW m p j * (if R i then 1 else 0) = ∑ i ∈ range (m + 1), if R i then binW m p i else 0 := by
    intro R _
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_mul, sum_binW, one_mul]
    split_ifs <;> simp
  have hdouble : ∀ (R R' : ℕ → Prop) [DecidablePred R] [DecidablePred R'], ∑ i ∈ range (m + 1),
      binW m p i * ∑ j ∈ range (m + 1),
      binW m p j * (if R i ∧ R' j then 1 else 0) =
      (∑ i ∈ range (m + 1), if R i then binW m p i else 0) *
        ∑ i ∈ range (m + 1), if R' i then binW m p i else 0 := by
    intro R R' _ _
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : R i
    · rw [ite_eq_left h]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      by_cases h' : R' j <;> simp [h, h']
    · rw [ite_eq_right h, zero_mul]
      simp [h]
  set π := C - p * b with hπ
  have hone : ∀ u : Fin (n + 1), pr E p (P u) = π := by
    intro u
    obtain ⟨v, huv⟩ : ∃ v : Fin (n + 1), u ≠ v := by
      have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
      obtain ⟨v, hv⟩ := exists_ne u
      exact ⟨v, hv.symm⟩
    have h1 : pr E p (P u) = p * (∑ i ∈ range (m + 1), binW m p i * ∑ j ∈ range (m + 1),
        binW m p j * (if i + 1 ≤ t then 1 else 0)) + (1 - p) * ∑ i ∈ range (m + 1), binW m p i *
          ∑ j ∈ range (m + 1), binW m p j * (if i ≤ t then 1 else 0) := by
      convert pr_two_degrees huv p fun i _ => i ≤ t
    rw [h1, hsingle fun i => i + 1 ≤ t, hsingle fun i => i ≤ t, hC', hCe]
    ring
  have htwo : ∀ u v : Fin (n + 1), u ≠ v → pr E p (fun S => P u S ∧ P v S) = π ^ 2 +
      p * (1 - p) * b ^ 2 := by
    intro u v huv
    have h1 : pr E p (fun S => P u S ∧ P v S) = p * (∑ i ∈ range (m + 1), binW m p i *
        ∑ j ∈ range (m + 1), binW m p j * (if i + 1 ≤ t ∧ j + 1 ≤ t then 1 else 0)) +
          (1 - p) * ∑ i ∈ range (m + 1), binW m p i *
            ∑ j ∈ range (m + 1), binW m p j * (if i ≤ t ∧ j ≤ t then 1 else 0) := by
      convert pr_two_degrees huv p fun i j => i ≤ t ∧ j ≤ t
    rw [h1, hdouble (fun i => i + 1 ≤ t) fun j => j + 1 ≤ t,
      hdouble (fun i => i ≤ t) fun j => j ≤ t,
      hC', hCe]
    ring
  have hπC : C / 2 ≤ π := by
    have h1 : p * b ≤ 1 * b := by gcongr
    have h2 : θ * C ≤ 1 / 2 * C := by gcongr
    rw [hπ]; linarith
  have hπ0 : 0 < π := by linarith
  -- the second moment
  let Z : Finset (Sym2 (Fin (n + 1))) → ℝ := fun S => ∑ v, if P v S then 1 else 0
  set μ := (n + 1) * π with hμ
  have hμ0 : 0 < μ := by positivity
  have hZ : ex E p Z = μ := by
    simp only [Z]
    rw [ex_sum]
    have h1 : ∀ v ∈ (univ : Finset (Fin (n + 1))), ex E p (fun S => if P v S then (1 : ℝ) else 0) =
        π := fun v _ => by rw [← hone v, pr_eq_ex]; congr!
    rw [sum_congr rfl h1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hZ2 : ex E p (fun S => Z S ^ 2) ≤ μ + (n + 1) ^ 2 * (π ^ 2 + p * (1 - p) * b ^ 2) := by
    have h1 : ∀ S, Z S ^ 2 = ∑ u, ∑ v, if P u S ∧ P v S then (1 : ℝ) else 0 := by
      intro S
      simp only [Z, sq, sum_mul_sum]
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      by_cases h1 : P u S <;> by_cases h2 : P v S <;> simp [h1, h2]
    simp only [h1]
    rw [ex_sum]
    have h2 : ∀ u ∈ (univ : Finset (Fin (n + 1))), ex E p (fun S => ∑ v,
        if P u S ∧ P v S then (1 : ℝ) else 0) ≤ π + (n + 1) * (π ^ 2 + p * (1 - p) * b ^ 2) := by
      intro u _
      rw [ex_sum]
      have h3 : ∀ v, ex E p (fun S => if P u S ∧ P v S then (1 : ℝ) else 0) =
          pr E p fun S => P u S ∧ P v S := fun v => by rw [pr_eq_ex]; congr!
      simp only [h3]
      rw [← add_sum_erase _ _ (mem_univ u)]
      refine add_le_add ?_ ?_
      · refine le_of_eq ((pr_congr fun S _ => ?_).trans (hone u))
        exact and_self_iff
      · rw [sum_congr rfl fun v hv => htwo u v (ne_of_mem_erase hv).symm, sum_const,
          card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.add_sub_cancel]
        have h4 : 0 ≤ π ^ 2 + p * (1 - p) * b ^ 2 := by positivity
        have h5 : (n : ℝ) ≤ n + 1 := by linarith
        gcongr
    refine (sum_le_sum h2).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hkey : μ ^ 2 * pr E p (fun S => ∀ v, t < #{x | s(v, x) ∈ S}) ≤
      μ + (n + 1) ^ 2 * (p * (1 - p) * b ^ 2) := by
    have h1 : ex E p (fun S => μ ^ 2 * if ∀ v, t < #{x | s(v, x) ∈ S} then 1 else 0) ≤
        ex E p fun S => (Z S ^ 2 + (-(2 * μ)) * Z S) + μ ^ 2 := by
      refine ex_mono hp0 hp1 fun S _ => ?_
      by_cases h2 : ∀ v, t < #{x | s(v, x) ∈ S}
      · have h3 : Z S = 0 := sum_eq_zero fun v _ => ite_eq_right (not_le.mpr (h2 v))
        rw [ite_eq_left h2, h3]
        linarith
      · rw [ite_eq_right h2, mul_zero]
        nlinarith [sq_nonneg (Z S - μ)]
    rw [ex_const_mul, ex_add, ex_add, ex_const_mul, ex_const, hZ] at h1
    have h4 : pr E p (fun S => ∀ v, t < #{x | s(v, x) ∈ S}) =
        ex E p fun S => if ∀ v, t < #{x | s(v, x) ∈ S} then 1 else 0 := by
      rw [pr_eq_ex]
      congr!
    have h5 : (n + 1 : ℝ) ^ 2 * (π ^ 2 + p * (1 - p) * b ^ 2) =
        μ ^ 2 + (n + 1) ^ 2 * (p * (1 - p) * b ^ 2) := by rw [hμ]; ring
    rw [h4]
    linarith
  have hμω : ω / 2 ≤ μ := by
    rw [hμ]
    have : (n + 1 : ℝ) * (C / 2) ≤ (n + 1) * π := by gcongr
    linarith
  have h1 : μ ≤ μ ^ 2 * (2 / ω) := by
    have h2 : 1 ≤ μ * (2 / ω) := by
      rw [mul_div_assoc', le_div_iff₀ hω]; linarith
    calc μ = μ * 1 := (mul_one μ).symm
      _ ≤ μ * (μ * (2 / ω)) := by gcongr
      _ = _ := by ring
  have h2 : (n + 1 : ℝ) ^ 2 * (p * (1 - p) * b ^ 2) ≤ μ ^ 2 * θ ^ 2 := by
    have h3 : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
    have h4 : b ≤ 2 * (θ * π) := by
      calc b ≤ θ * C := hb
        _ ≤ θ * (2 * π) := by gcongr; linarith
        _ = _ := by ring
    calc (n + 1 : ℝ) ^ 2 * (p * (1 - p) * b ^ 2) ≤ (n + 1) ^ 2 * (1 / 4 * (2 * (θ * π)) ^ 2) := by
          gcongr
      _ = _ := by rw [hμ]; ring
  have h3 : μ ^ 2 * pr E p (fun S => ∀ v, t < #{x | s(v, x) ∈ S}) ≤ μ ^ 2 * (2 / ω + θ ^ 2) := by
    rw [mul_add]; linarith
  exact le_of_mul_le_mul_left h3 (by positivity)

/- The parameters of the threshold for any density. -/
private theorem dense_threshold_params {D l r μ ω M' : ℝ} (hl : 10 ^ 6 ≤ l) (hD : l ^ 19 ≤ D)
    (hr : r = √l) (hμ : μ = √D) (hω : 1 ≤ ω) (hωl : 40 * ω ≤ l) (hM : D ≤ M') :
    0 < r ∧ 0 < μ ∧ r ≤ l ∧ 40 * r ≤ μ ∧ r ^ 2 = l ∧ μ ^ 2 = D ∧ ∃ g J : ℕ,
      2 * μ / l ^ 2 ≤ g ∧ (g : ℝ) ≤ 3 * μ / l ^ 2 ∧ 1 ≤ J ∧ μ / (80 * r) ≤ J ∧
      8 * (μ * r) + 3 + J ≤ 10 * r / μ * D ∧ 4 * (10 * r / μ) * J ≤ 1 ∧
      4 * (10 * r / μ) * (g + 1) ≤ 1 ∧ 3 * ω * (g + 8 * (μ * r) + 3) + 1 < M' + 1 := by
  have hl0 : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hr1 : 1 ≤ r := by rw [hr]; exact Real.one_le_sqrt.mpr hl1
  have hr2 : r ^ 2 = l := by rw [hr]; exact Real.sq_sqrt hl0.le
  have hμ2 : μ ^ 2 = D := by rw [hμ]; exact Real.sq_sqrt hD0.le
  have hrl : r ≤ l := by nlinarith
  have hr0 : 0 < r := by linarith
  have hμ9 : l ^ 9 ≤ μ := by
    rw [hμ]
    refine Real.le_sqrt_of_sq_le ?_
    calc (l ^ 9) ^ 2 = l ^ 18 := by ring
      _ ≤ l ^ 19 := pow_le_pow_right₀ hl1 (by norm_num)
      _ ≤ D := hD
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) hμ9
  have hμ4 : 10 ^ 6 * l ^ 3 ≤ μ := by
    calc 10 ^ 6 * l ^ 3 ≤ l * l ^ 3 := by gcongr
      _ = l ^ 4 := by ring
      _ ≤ l ^ 9 := pow_le_pow_right₀ hl1 (by norm_num)
      _ ≤ μ := hμ9
  have hl3 : l ≤ l ^ 3 := le_self_pow₀ hl1 (by norm_num)
  have hl2 : l ≤ l ^ 2 := le_self_pow₀ hl1 (by norm_num)
  have hx : 100 ≤ μ / (40 * r) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  obtain ⟨J, hJ1, hJ2⟩ : ∃ J : ℕ, (J : ℝ) ≤ μ / (40 * r) ∧ μ / (80 * r) ≤ J := by
    refine ⟨⌊μ / (40 * r)⌋₊, Nat.floor_le (by positivity), ?_⟩
    have h1 := Nat.lt_floor_add_one (μ / (40 * r))
    have h2 : μ / (80 * r) = μ / (40 * r) / 2 := by field_simp; norm_num
    linarith
  have hy : 1 ≤ μ / l ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have : l ^ 2 ≤ l ^ 3 := pow_le_pow_right₀ hl1 (by norm_num)
    linarith
  obtain ⟨g, hg1, hg2⟩ : ∃ g : ℕ, 2 * μ / l ^ 2 ≤ g ∧ (g : ℝ) ≤ 2 * μ / l ^ 2 + 1 :=
    ⟨⌈2 * μ / l ^ 2⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  have hg3 : (g : ℝ) ≤ 3 * μ / l ^ 2 := by
    have h1 : 2 * μ / l ^ 2 = 2 * (μ / l ^ 2) := by ring
    have h2 : 3 * μ / l ^ 2 = 3 * (μ / l ^ 2) := by ring
    linarith
  have hκD : 10 * r / μ * D = 10 * (μ * r) := by rw [← hμ2]; field_simp
  have hJμ : (J : ℝ) ≤ μ * r / 40 := by
    refine hJ1.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hμr : μ ≤ μ * r := by nlinarith
  refine ⟨hr0, hμ0, hrl, by linarith, hr2, hμ2, g, J, hg1, hg3, ?_, hJ2, ?_, ?_, ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ J := by
      have h2 : μ / (80 * r) = μ / (40 * r) / 2 := by field_simp; norm_num
      linarith
    exact_mod_cast h1
  · rw [hκD]; linarith
  · calc 4 * (10 * r / μ) * J ≤ 4 * (10 * r / μ) * (μ / (40 * r)) := by gcongr
      _ = 1 := by field_simp; norm_num
  · calc 4 * (10 * r / μ) * (g + 1) ≤ 4 * (10 * r / μ) * (4 * (μ / l ^ 2)) := by
          have h2 : 3 * μ / l ^ 2 = 3 * (μ / l ^ 2) := by ring
          gcongr; linarith
      _ = 160 * (r / l ^ 2) := by field_simp; norm_num
      _ ≤ 160 * (l / l ^ 2) := by gcongr
      _ = 160 / l := by field_simp
      _ ≤ 1 := by rw [div_le_one hl0]; linarith
  · have h1 : (g : ℝ) ≤ μ * r := by
      refine hg3.trans ?_
      rw [div_le_iff₀ (by positivity)]
      have h2 : 3 * μ ≤ μ * r * 3 := by linarith
      refine h2.trans ?_
      gcongr
      linarith
    have h2 : (g : ℝ) + 8 * (μ * r) + 3 ≤ 10 * (μ * r) := by linarith
    have h3 : 3 * ω * (g + 8 * (μ * r) + 3) ≤ 3 * ω * (10 * (μ * r)) := by gcongr
    have h4 : 3 * ω * (10 * (μ * r)) ≤ l * l * μ := by
      calc 3 * ω * (10 * (μ * r)) = 30 * ω * r * μ := by ring
        _ ≤ l * l * μ := by gcongr; linarith
    have h5 : l * l * μ < μ * μ := by
      gcongr
      calc l * l = l ^ 2 := by ring
        _ ≤ l ^ 3 := pow_le_pow_right₀ hl1 (by norm_num)
        _ < 10 ^ 6 * l ^ 3 := by
            have : 0 < l ^ 3 := by positivity
            linarith
        _ ≤ μ := hμ4
    have h6 : μ * μ = D := by rw [← hμ2]; ring
    linarith

/- The threshold for any density. -/
private theorem dense_threshold {m : ℕ} {p q l ω : ℝ} (hm : (100 : ℝ) ≤ m) (hl : 10 ^ 6 ≤ l)
    (hlq : l = Real.log ((m + 1 + 1 : ℕ) : ℝ)) (hω1 : 1 ≤ ω) (hωl : 40 * ω ≤ l) (hq0 : 0 < q)
    (hqp : q ≤ p) (hqp' : q ≤ 1 - p) (hqe : q = p ∨ q = 1 - p) (hqn : l ^ 20 ≤ q * (m + 2)) :
    ∃ g t : ℕ, √(((m + 1 + 1 : ℕ) : ℝ) * q) / l ^ 2 ≤ g ∧ ω ≤ (m + 2) * binC m p t ∧
      (t : ℝ) + g ≤ (m + 1) * p ∧ (m + 2) * binW m p (t + g) ≤ 1 / l * ω ∧
      (m + 2) * binC m p t * (g * ((m + 2) * binW m p (t + g))) ≤ 6480 * ω ^ 2 / l := by
  have hcast : ((m + 1 + 1 : ℕ) : ℝ) = m + 2 := by push_cast; ring
  have hl0 : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  set D := ((m : ℝ) + 1) * q with hD
  have hp0' : 0 < p := hq0.trans_le hqp
  have hp1' : p < 1 := by linarith
  have hD19 : l ^ 19 ≤ D := by
    have h1 : q * ((m : ℝ) + 2) ≤ 2 * D := by rw [hD]; nlinarith
    have h2 : 2 * l ^ 19 ≤ l ^ 20 := by
      calc 2 * l ^ 19 ≤ l * l ^ 19 := by gcongr; linarith
        _ = _ := by ring
    linarith
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD19
  have hDm : D ≤ (m : ℝ) + 1 := by
    have : q ≤ 1 := by linarith
    rw [hD]; nlinarith
  obtain ⟨hr0, hμ0, hrl, hrμ, hr2, hμ2, g, J, g1, g2, J1, J2, c1, c2, c3, c4⟩ :=
    dense_threshold_params hl hD19 rfl rfl hω1 hωl hDm
  have hμ9 : l ^ 9 ≤ √D := by
    refine Real.le_sqrt_of_sq_le ?_
    calc (l ^ 9) ^ 2 = l ^ 18 := by ring
      _ ≤ l ^ 19 := pow_le_pow_right₀ hl1 (by norm_num)
      _ ≤ D := hD19
  have hgap : √(((m + 1 + 1 : ℕ) : ℝ) * q) / l ^ 2 ≤ g := by
    refine le_trans ?_ g1
    gcongr
    rw [Real.sqrt_le_left (by positivity), mul_pow, hμ2, hcast, hD]
    nlinarith
  generalize √l = r at *
  generalize √D = μ at *
  have hκ1 : 10 * r / μ ≤ 1 / 4 := by
    rw [div_le_iff₀ hμ0]; linarith
  have hexp : ((m : ℝ) + 2) * (2 * Real.exp (-((8 * (μ * r)) ^ 2 / (4 * D)))) < 1 := by
    have h1 : (8 * (μ * r)) ^ 2 / (4 * D) = 16 * Real.log ((m + 1 + 1 : ℕ) : ℝ) := by
      rw [← hlq, mul_pow, mul_pow, hμ2, hr2]; field_simp; norm_num
    have h2 := large_deviation (n := m + 1 + 1) (by rw [hcast]; linarith)
      (x := 16 * Real.log ((m + 1 + 1 : ℕ) : ℝ)) le_rfl
    rw [h1]
    rw [hcast] at h2 ⊢
    refine lt_of_le_of_lt h2 ?_
    rw [div_lt_one (by positivity)]
    exact one_lt_pow₀ (by linarith) (by norm_num)
  have hDp : 10 * r / μ * D ≤ 10 * r / μ * ((m + 1) * p) := by rw [hD]; gcongr
  have hDp' : 10 * r / μ * D ≤ 10 * r / μ * ((m + 1) * (1 - p)) := by rw [hD]; gcongr
  have hs1 : 8 * (μ * r) ≤ 2 * D := by
    have h1 : μ * (4 * r) ≤ μ * μ := by gcongr; linarith
    have h2 : μ * μ = D := by rw [← hμ2]; ring
    linarith
  have hDq : p * m ≤ D ∨ (1 - p) * m ≤ D := by
    rcases hqe with h | h
    · left; rw [hD, h]; nlinarith
    · right; rw [hD, h]; nlinarith
  obtain ⟨t, t1, t2, t3, t4⟩ := exists_threshold_general (m := m) (g := g) (J := J) (p := p)
    (ω := ω) (s := 8 * (μ * r)) (κ := 10 * r / μ) (M := D) hp0' hp1' (by positivity) hκ1 hD0 hDq
    hω1 (by positivity) hs1 hexp (c1.trans hDp) (c1.trans hDp') J1 c2 c3 (by linarith)
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast J1
  have hJl : 9 * l ≤ J := by
    refine le_trans ?_ J2
    rw [le_div_iff₀ (by positivity)]
    calc 9 * l * (80 * r) ≤ 9 * l * (80 * l) := by gcongr
      _ = 720 * l ^ 2 := by ring
      _ ≤ l * l ^ 2 := by gcongr; linarith
      _ = l ^ 3 := by ring
      _ ≤ l ^ 9 := pow_le_pow_right₀ hl1 (by norm_num)
      _ ≤ μ := hμ9
  have h0 : 0 ≤ (m + 2) * binW m p (t + g) :=
    mul_nonneg (by linarith) (binW_nonneg hp0'.le hp1'.le _)
  refine ⟨g, t, hgap, t1, t3, t4.trans ?_, ?_⟩
  · calc 9 * ω / J ≤ 9 * ω / (9 * l) := by gcongr
      _ = _ := by field_simp
  · calc (m + 2) * binC m p t * (g * ((m + 2) * binW m p (t + g))) ≤
          3 * ω * (g * (9 * ω / J)) := by gcongr
      _ ≤ 3 * ω * (3 * μ / l ^ 2 * (9 * ω / (μ / (80 * r)))) := by gcongr
      _ = 6480 * ω ^ 2 * (r / l ^ 2) := by field_simp; norm_num
      _ ≤ 6480 * ω ^ 2 * (l / l ^ 2) := by gcongr
      _ = 6480 * ω ^ 2 / l := by field_simp

open Classical in
/- Two different vertices rarely have small and close degrees. -/
private theorem pr_exists_close_le {m g t : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (htg : (t : ℝ) + g ≤ (m + 1) * p) :
    pr (completeBoard (m + 1 + 1)) p (fun S => ∃ a ∈
      (univ : Finset (Fin (m + 1 + 1) × Fin (m + 1 + 1))), a.1 ≠ a.2 ∧
        (#{x | s(a.1, x) ∈ S} ≤ t ∧ #{x | s(a.1, x) ∈ S} ≤ #{x | s(a.2, x) ∈ S} ∧
        #{x | s(a.2, x) ∈ S} < #{x | s(a.1, x) ∈ S} + g)) ≤
      (m + 2) * binC m p t * (g * ((m + 2) * binW m p (t + g))) := by
  have E2 : ∀ u v : Fin (m + 1 + 1), u ≠ v → _ := fun u v huv =>
    pr_close_pair_le (n := m + 1) (g := g) (t := t) (p := p) hp0 hp1
      (by rw [Nat.add_sub_cancel]; exact htg) huv
  rw [Nat.add_sub_cancel] at E2
  have hb0 : 0 ≤ binC m p t * (g * binW m p (t + g)) :=
    mul_nonneg (binC_mono_nonneg hp0 hp1.le t)
      (mul_nonneg (by positivity) (binW_nonneg hp0 hp1.le _))
  refine (pr_exists_le _ _ hp0 hp1.le).trans ?_
  have hc : ∑ _a : Fin (m + 1 + 1) × Fin (m + 1 + 1), binC m p t * (g * binW m p (t + g)) =
      (m + 2) * binC m p t * (g * ((m + 2) * binW m p (t + g))) := by
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  rw [← hc]
  refine sum_le_sum fun a _ => ?_
  by_cases ha : a.1 = a.2
  · refine le_trans (le_of_eq ?_) hb0
    unfold pr
    exact sum_eq_zero fun S _ => ite_eq_right fun h => h.1 ha
  · exact le_trans (pr_mono hp0 hp1.le fun S _ h => h.2) (E2 a.1 a.2 ha)

open Classical in
/-- For every `ε > 0` and all sufficiently large `n`, uniformly for `p ∈ [0, 1]` with `n min(p, 1
- p) ≥ (log n) ^ 20`, the probability that no vertex has degree at least `√(n min(p, 1 - p)) /
(log n) ^ 2` below all other degrees in `G(n, p)` is at most `ε`. -/
theorem pr_no_gap_dense (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in Filter.atTop, ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
    Real.log n ^ 20 ≤ p * n → Real.log n ^ 20 ≤ (1 - p) * n →
    pr (completeBoard n) p (fun S => ¬ ∃ x₀, ∀ v, v ≠ x₀ →
      (#{u | s(x₀, u) ∈ S} : ℝ) + √(n * min p (1 - p)) / Real.log n ^ 2 ≤ #{u | s(v, u) ∈ S}) ≤
      ε := by
  have hlog : Filter.Tendsto (fun n : ℕ => Real.log n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  set ω := 8 / ε + 1 with hω
  have hω1 : 1 ≤ ω := by have : 0 < 8 / ε := by positivity
                         linarith
  filter_upwards [hlog.eventually_ge_atTop (10 ^ 6), hlog.eventually_ge_atTop (40 * ω),
    hlog.eventually_ge_atTop (26000 * ω ^ 2 / ε), hlog.eventually_ge_atTop (2 * 10 ^ 6 / ε),
    Filter.eventually_ge_atTop 102] with n hl hωl hl2 hl3 hn p hp0 hp1 hpn hqn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 := ⟨n - 2, by omega⟩
  have hcast : ((m + 1 + 1 : ℕ) : ℝ) = m + 2 := by push_cast; ring
  have hm : (100 : ℝ) ≤ m := by exact_mod_cast (by omega : 100 ≤ m)
  obtain ⟨l, hlq⟩ : ∃ l, l = Real.log ((m + 1 + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hlq] at hl hωl hl2 hl3 hpn hqn ⊢
  have hl0 : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  obtain ⟨q, hq⟩ : ∃ q, q = min p (1 - p) := ⟨_, rfl⟩
  rw [← hq]
  have hqe : q = p ∨ q = 1 - p := by rw [hq]; exact min_choice _ _
  have hqn' : l ^ 20 ≤ q * (m + 2) := by
    rw [hcast] at hpn hqn
    rcases hqe with h | h <;> rw [h] <;> assumption
  have hq0 : 0 < q := by
    by_contra hno
    push Not at hno
    have h1 : q * ((m : ℝ) + 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hno (by linarith)
    have h2 : 0 < l ^ 20 := by positivity
    linarith
  have hqp : q ≤ p := by rw [hq]; exact min_le_left _ _
  have hqp' : q ≤ 1 - p := by rw [hq]; exact min_le_right _ _
  have hp1' : p < 1 := by linarith
  obtain ⟨g, t, hgap, t1, t3, t4, t5⟩ := dense_threshold hm hl hlq hω1 hωl hq0 hqp hqp' hqe hqn'
  have hm2 : (0 : ℝ) < m + 2 := by linarith
  have hlinv : 1 / l ≤ ε / 4 := by
    rw [div_le_div_iff₀ hl0 (by norm_num)]
    rw [div_le_iff₀ hε] at hl3
    linarith
  -- one value carries a small part
  have hmono : binW m p t ≤ binW m p (t + g) := by
    have h1 : ∀ i : ℕ, i ≤ g → binW m p t ≤ binW m p (t + i) := by
      intro i
      induction i with
      | zero => intro _; exact le_rfl
      | succ i ih =>
        intro hi
        refine (ih (by omega)).trans (binW_le_succ (m := m) (s := t + i) hp0 hp1' ?_)
        have : (i : ℝ) + 1 ≤ g := by exact_mod_cast hi
        push_cast; linarith
    exact h1 g le_rfl
  have hb : binW m p t ≤ 1 / l * binC m p t := by
    refine le_of_mul_le_mul_left ?_ hm2
    calc (m + 2) * binW m p t ≤ (m + 2) * binW m p (t + g) := by gcongr
      _ ≤ 1 / l * ω := t4
      _ ≤ 1 / l * ((m + 2) * binC m p t) := by gcongr
      _ = _ := by ring
  have E1 := pr_no_small_general (n := m + 1) (t := t) (p := p) (ω := ω) (θ := 1 / l) (by omega) hp0
    hp1 (by linarith) (by rw [div_le_div_iff₀ hl0 (by norm_num)]; linarith)
    (by push_cast; linarith) (by rw [Nat.add_sub_cancel]; exact hb)
  have E3 := (pr_exists_close_le (m := m) (g := g) (t := t) hp0 hp1' t3).trans t5
  have o1 := (pr_or_le (E := completeBoard (m + 1 + 1)) hp0 hp1).trans (add_le_add E1 E3)
  refine le_trans (pr_mono hp0 hp1 fun S _ hS => ?_) (o1.trans ?_)
  · by_contra hno
    simp only [not_or] at hno
    obtain ⟨n1, n2⟩ := hno
    refine hS ?_
    obtain ⟨x₀, -, hx₀⟩ := exists_min_image (univ : Finset (Fin (m + 1 + 1)))
      (fun v => #{x | s(v, x) ∈ S}) ⟨0, mem_univ _⟩
    refine ⟨x₀, fun v hv => ?_⟩
    push Not at n1
    obtain ⟨w, hw⟩ := n1
    have hx₀t : #{x | s(x₀, x) ∈ S} ≤ t := (hx₀ w (mem_univ w)).trans hw
    by_contra hlt
    push Not at hlt
    refine n2 ⟨(x₀, v), mem_univ _, hv.symm, hx₀t, hx₀ v (mem_univ v), ?_⟩
    have h1 : (#{x | s(v, x) ∈ S} : ℝ) < #{x | s(x₀, x) ∈ S} + g := by linarith
    exact_mod_cast h1
  · have b1 : 2 / ω ≤ ε / 4 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      have : ε * ω = 8 + ε := by rw [hω]; field_simp
      linarith
    have b2 : (1 / l) ^ 2 ≤ 1 / l := by
      have h3 : 1 / l ≤ 1 := by rw [div_le_one hl0]; exact hl1
      have h4 : 0 ≤ 1 / l := by positivity
      nlinarith
    have b3 : 6480 * ω ^ 2 / l ≤ ε / 4 := by
      rw [div_le_div_iff₀ hl0 (by norm_num)]
      rw [div_le_iff₀ hε] at hl2
      linarith [sq_nonneg ω]
    linarith

end MathlibExt.GraphTheory.HamiltonCyclePacking
