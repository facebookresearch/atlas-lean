/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TestingQuantileSecondOrder

open InformationTheory Filter Real Set Finset
open scoped Topology

-- Identical one-atom laws have a jump, not a continuous limiting CDF.
-- The quantile transfer still yields a zero square-root-order correction.
example : let β := sInf {b : ℝ | ∃ f : Unit → ℝ, (∀ x, f x ∈ Icc (0:ℝ) 1) ∧
      (1/2 : ℝ) ≤ f () ∧ f () = b}
    Tendsto (fun n : ℕ => -log β/sqrt n) atTop (𝓝 0) := by
  let F := fun x : ℝ => if x<0 then (0:ℝ) else 1
  have cross : (∀ x < 0, F x < 1/2) ∧ (∀ x > 0, 1/2 < F x) := by
    constructor
    · intro x hx;norm_num [F,hx]
    · intro x hx;norm_num [F,not_lt.mpr (le_of_lt hx)]
  have cdf (u : ℝ) : Tendsto (fun n : ℕ => ∑ _x : Unit, if log ((1:ℝ)/1) ≤
      n*(0:ℝ)+sqrt n*u then (1:ℝ) else 0) atTop (𝓝 (F u)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have pos := sqrt_pos.mpr (Nat.cast_pos.mpr hn : 0<(n:ℝ))
    by_cases hu : u < 0
    · simp [F,hu,not_le.mpr (mul_neg_of_pos_of_neg pos hu)]
    · simp [F,hu,mul_nonneg pos.le (le_of_not_gt hu)]
  have h := (testing_quantile_second_order (fun _ => Unit) (fun _ _ => 1)
    (fun _ _ => 1) (by simp) (by simp) (by simp) (by simp) 0 (1/2) 0
    (by constructor <;> norm_num) F cross (fun u _ => cdf u)).2
  norm_num at h ⊢
  exact h

-- Two atoms whose likelihood CDF converges away from the crossing but oscillates at it.
-- With `r n = n + √n + (-1)^n`, atom `true` has `P_n = 1 - 1/(n+2)` and `Q_n = P_n exp (-r n)`,
-- and atom `false` carries the complementary masses. At `D = t = 1` the CDF tends to `0` below
-- `1` and to `1` above `1`, while at `u = 1` the atom `true` is counted only for odd `n`.
-- With `ε = 1/2` the theorem gives `0 < β n ≤ 1` and the nonzero centred limit `1`.
private noncomputable def r (n : ℕ) : ℝ := n + sqrt n + (-1) ^ n
private noncomputable def pt (n : ℕ) : ℝ := 1 - 1 / (n + 2)
private noncomputable def P2 (n : ℕ) : Bool → ℝ := fun b => if b then pt n else 1 - pt n
private noncomputable def Q2 (n : ℕ) : Bool → ℝ :=
  fun b => if b then pt n * exp (-r n) else 1 - pt n * exp (-r n)

private lemma pt_pos (n : ℕ) : 0 < pt n ∧ pt n < 1 := by
  have h : (0 : ℝ) < n + 2 := by positivity
  have h1 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (by linarith [n.cast_nonneg' (α := ℝ)])
  constructor
  · unfold pt; linarith
  · unfold pt; linarith [div_pos one_pos h]

private lemma r_ge (n : ℕ) (hn : 0 < n) : 1 ≤ r n := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : (1 : ℝ) ≤ sqrt n := by rw [show (1 : ℝ) = sqrt 1 by simp]; exact sqrt_le_sqrt h1
  have hm : (-1 : ℝ) ≤ (-1) ^ n := by
    rcases neg_one_pow_eq_or ℝ n with h | h <;> norm_num [h]
  unfold r; linarith

private lemma r_nonneg (n : ℕ) : 0 ≤ r n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num [r]
  · linarith [r_ge n hn]

private lemma q_true_lt (n : ℕ) : pt n * exp (-r n) < 1 := by
  have h := pt_pos n
  have he : exp (-r n) ≤ 1 := exp_le_one_iff.mpr (by linarith [r_nonneg n])
  nlinarith [exp_pos (-r n)]

private lemma log_true (n : ℕ) : log (P2 n true / Q2 n true) = r n := by
  have h := (pt_pos n).1
  simp only [P2, Q2, ite_true]
  rw [div_mul_eq_div_div, div_self h.ne', one_div, ← exp_neg, neg_neg, log_exp]

private lemma log_false_nonpos (n : ℕ) : log (P2 n false / Q2 n false) ≤ 0 := by
  have h := pt_pos n
  have he : exp (-r n) ≤ 1 := exp_le_one_iff.mpr (by linarith [r_nonneg n])
  have hq : 0 < 1 - pt n * exp (-r n) := by linarith [q_true_lt n]
  simp only [P2, Q2, Bool.false_eq_true, ite_false]
  apply log_nonpos (div_nonneg (by linarith) hq.le)
  rw [div_le_one hq]; nlinarith [exp_pos (-r n)]

private lemma neg_one_pow_bound (n : ℕ) : -1 ≤ (-1 : ℝ) ^ n ∧ (-1 : ℝ) ^ n ≤ 1 := by
  rcases neg_one_pow_eq_or ℝ n with h | h <;> norm_num [h]

example : let β := fun n => sInf {b | ∃ f : Bool → ℝ, (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧
      1 - 1 / 2 ≤ ∑ x, P2 n x * f x ∧ (∑ x, Q2 n x * f x) = b}
    (∀ n, 0 < β n ∧ β n ≤ 1) ∧
      Tendsto (fun n : ℕ => (-log (β n) - n * 1) / sqrt n) atTop (𝓝 1) := by
  let F : ℝ → ℝ := fun u => if u < 1 then 0 else 1
  have hs := tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hp : ∀ n x, 0 < P2 n x := by
    intro n x; have h := pt_pos n
    cases x <;> simp [P2] <;> linarith
  have hq : ∀ n x, 0 < Q2 n x := by
    intro n x; have h := pt_pos n
    cases x
    · simp only [Q2, Bool.false_eq_true, ite_false]; linarith [q_true_lt n]
    · simp only [Q2, ite_true]; exact mul_pos h.1 (exp_pos _)
  have pn : ∀ n, ∑ x, P2 n x = 1 := by intro n; simp [P2]
  have qn : ∀ n, ∑ x, Q2 n x = 1 := by intro n; simp [Q2]
  have cross : (∀ x < 1, F x < 1 / 2) ∧ (∀ x > 1, 1 / 2 < F x) := by
    constructor
    · intro x hx; norm_num [F, hx]
    · intro x hx; norm_num [F, not_lt.mpr hx.le]
  -- eventually the `false` atom is counted, at every cutoff `u`
  have false_in (u : ℝ) : ∀ᶠ n : ℕ in atTop,
      log (P2 n false / Q2 n false) ≤ n * 1 + sqrt n * u := by
    filter_upwards [hs.eventually_ge_atTop (-u)] with n hn
    have e : sqrt n * sqrt n = (n : ℝ) := mul_self_sqrt n.cast_nonneg
    have : 0 ≤ (n : ℝ) * 1 + sqrt n * u := by
      simp only [Function.comp] at hn
      nlinarith [mul_nonneg (sqrt_nonneg (n : ℝ)) (show 0 ≤ sqrt (n : ℝ) + u by linarith)]
    exact (log_false_nonpos n).trans this
  have cdf : ∀ u : ℝ, u ≠ 1 → Tendsto (fun n : ℕ => ∑ x, if log (P2 n x / Q2 n x) ≤
      n * 1 + sqrt n * u then P2 n x else 0) atTop (𝓝 (F u)) := by
    intro u hu
    rcases lt_or_gt_of_ne hu with hl | hg
    · -- below the crossing only the `false` atom, of mass `1 / (n + 2)`, is counted
      have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        refine this.congr fun n => ?_
        simp only [Function.comp, Nat.cast_add, Nat.cast_one]; ring_nf
      rw [show F u = 0 by simp [F, hl]]
      refine hlim.congr' ?_
      filter_upwards [false_in u, hs.eventually_gt_atTop (1 / (1 - u))] with n hf hn
      simp only [Function.comp] at hn
      have hpos : 0 < 1 - u := by linarith
      have h1 : 1 < sqrt n * (1 - u) := by rwa [div_lt_iff₀ hpos] at hn
      have hnot : ¬ log (P2 n true / Q2 n true) ≤ n * 1 + sqrt n * u := by
        rw [log_true]; unfold r; have := neg_one_pow_bound n; intro h; nlinarith
      simp only [Fintype.sum_bool, hnot, hf, ite_false, ite_true, zero_add]
      simp [P2, pt]
    · -- above the crossing both atoms are counted
      rw [show F u = 1 by simp [F, not_lt.mpr hg.le]]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [false_in u, hs.eventually_gt_atTop (1 / (u - 1))] with n hf hn
      simp only [Function.comp] at hn
      have hpos : 0 < u - 1 := by linarith
      have h1 : 1 < sqrt n * (u - 1) := by rwa [div_lt_iff₀ hpos] at hn
      have hin : log (P2 n true / Q2 n true) ≤ n * 1 + sqrt n * u := by
        rw [log_true]; unfold r; have := neg_one_pow_bound n; nlinarith
      simp only [Fintype.sum_bool, hin, hf, ite_true]
      simp [P2]
  exact testing_quantile_second_order (fun _ => Bool) P2 Q2 hp hq pn qn 1 (1 / 2) 1
    (by norm_num) F cross cdf
