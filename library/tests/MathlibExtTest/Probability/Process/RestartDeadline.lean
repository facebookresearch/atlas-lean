/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.RestartDeadline
import Mathlib.Tactic

/-!
# A deadline where no periodic restart is optimal

Runs are iid; each finishes at time two with probability $1/2$, at time three with probability
$1/10$,
and never otherwise. At horizon seven the best schedule uses two blocks of length two and
one of length three. No repeated single cutoff, even with a truncated final block, matches it.
-/

namespace MathlibExtTest.RestartDeadline

open ProbabilityTheory.DeadlineRestart Finset

private noncomputable def q (n : ℕ) : ℝ := if n < 2 then 1 else if n = 2 then 1 / 2 else 2 / 5

-- A ten-point equiprobable experiment, including four infinite runtime atoms.
private def time (i : Fin 10) : ℕ∞ := if i.val < 5 then 2 else if i.val = 5 then 3 else ⊤

example (n : ℕ) : ((univ.filter (fun i : Fin 10 ↦ (n : ℕ∞) < time i)).card : ℝ) / 10 = q n := by
  rcases n with _ | _ | _ | n
  · norm_num [q, show (univ.filter (fun i : Fin 10 ↦ (0 : ℕ∞) < time i)).card = 10 by decide]
  · norm_num [q, show (univ.filter (fun i : Fin 10 ↦ (1 : ℕ∞) < time i)).card = 10 by decide]
  · norm_num [q, show (univ.filter (fun i : Fin 10 ↦ (2 : ℕ∞) < time i)).card = 5 by decide]
  · have E : univ.filter (fun i : Fin 10 ↦ ((n + 3 : ℕ) : ℕ∞) < time i) =
        univ.filter (fun i : Fin 10 ↦ 5 < i.val) := by
      apply Finset.filter_congr; intro i _
      have h2 : (2 : ℕ∞) ≤ ((n + 3 : ℕ) : ℕ∞) := by exact_mod_cast (show 2 ≤ n + 3 by omega)
      have h3 : (3 : ℕ∞) ≤ ((n + 3 : ℕ) : ℕ∞) := by exact_mod_cast (show 3 ≤ n + 3 by omega)
      by_cases h : i.val < 5
      · simp only [time, ite_eq_left h, not_lt_of_ge h2, not_lt_of_ge h.le]
      · by_cases e : i.val = 5
        · have et : time i = 3 := by simp [time, e]
          rw [et]; exact iff_of_false (not_lt_of_ge h3) (by omega)
        · simp only [time, ite_eq_right h, ite_eq_right e, show 5 < i.val by omega, iff_true]
          exact ENat.natCast_lt_top _
    change ((_ : Finset (Fin 10)).card : ℝ) / 10 = _
    rw [E]; norm_num [q, show (univ.filter (fun i : Fin 10 ↦ 5 < i.val)).card = 4 by decide]

private def plan : Composition 7 := ⟨[2, 2, 3], by decide, rfl⟩

private noncomputable def cert : ℕ → ℝ
  | 0 | 1 => 1
  | 2 => 1 / 2
  | 3 => 2 / 5
  | 4 => 1 / 4
  | 5 => 1 / 5
  | 6 => 1 / 8
  | _ => 1 / 10

private lemma cert_step (b n : ℕ) (hb : 0 < b) (hs : b + n ≤ 7) : cert (b + n) ≤ q b * cert n := by
  have h₁ : b ≤ 7 := by omega
  have h₂ : n ≤ 7 := by omega
  interval_cases b <;> interval_cases n <;> norm_num [cert, q] at *

private lemma frontier7 : deadlineTail q 7 = 1 / 10 := by
  have qn (b : ℕ) : 0 ≤ q b := by unfold q; split_ifs <;> norm_num
  have bounds (n : ℕ) (hn : n ≤ 7) : cert n ≤ deadlineTail q n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero =>
        obtain ⟨c, hc⟩ := exists_scheduleTail_eq_deadlineTail q 0
        rw [← hc]; simp [scheduleTail, c.blocks_eq_nil.mpr rfl, cert]
      | succ n =>
        rw [deadlineTail_succ q qn]; apply le_inf'; intro j _
        have add : j.val + 1 + (n - j.val) = n + 1 := by omega
        calc cert (n + 1) = cert (j.val + 1 + (n - j.val)) := congrArg cert add.symm
             _ ≤ q (j.val + 1) * cert (n - j.val) := cert_step _ _ (by omega) (add.trans_le hn)
             _ ≤ _ := mul_le_mul_of_nonneg_left (ih _ (by omega) (by omega)) (qn _)
  have val : scheduleTail q plan = 1 / 10 := by norm_num [scheduleTail, plan, q]
  exact le_antisymm ((inf'_le (scheduleTail q) (mem_univ plan)).trans_eq val) (bounds 7 le_rfl)

example : deadlineTail q 7 = 1 / 10 ∧ ∀ b : ℕ, (hb : 0 < b) →
    deadlineTail q 7 < scheduleTail q (periodicPlan 7 b hb) := by
  refine ⟨frontier7, fun b hb ↦ ?_⟩
  rw [frontier7, scheduleTail_periodic]
  by_cases h : b ≤ 7
  · interval_cases b <;> norm_num [q] at *
  · rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; norm_num [q]

-- The best periodic miss probability is attained, not just strictly above the frontier.
example : scheduleTail q (periodicPlan 7 2 (by decide)) = 1 / 8 ∧
    ∀ b : ℕ, (hb : 0 < b) → 1 / 8 ≤ scheduleTail q (periodicPlan 7 b hb) := by
  constructor
  · rw [scheduleTail_periodic]; norm_num [q]
  · intro b hb; rw [scheduleTail_periodic]
    by_cases h : b ≤ 7
    · interval_cases b <;> norm_num [q] at *
    · rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; norm_num [q]

-- Completion wins at the boundary: the first block succeeds exactly at time two.
example : finish [2, 3] (fun _ ↦ 2) = 2 := by norm_num [finish]


-- Period two gives the best exponential rate and is exactly optimal on every even horizon.
-- At seven, the preceding example shows that this does not give finite-horizon optimality.
example (m : ℕ) : deadlineTail q (m * 2) = (1 / 2 : ℝ) ^ m := by
  let a := (1 / 2 : ℝ) ^ (2 : ℝ)⁻¹
  have ha : 0 ≤ a := Real.rpow_nonneg (by norm_num) _
  have sq : a ^ 2 = 1 / 2 := Real.rpow_inv_natCast_pow (by norm_num) (by decide : 2 ≠ 0)
  have small : a ≤ 4 / 5 := by nlinarith [sq, ha]
  have a1 : a ≤ 1 := by linarith
  have pw (b : ℕ) (hb : 1 ≤ b) : a ^ b ≤ q b := by
    rcases le_or_gt b 2 with h | h
    · interval_cases b <;> norm_num [q, sq] at *; linarith
    · calc a ^ b ≤ a ^ 3 := pow_le_pow_of_le_one ha a1 (by omega)
           _ ≤ 2 / 5 := by rw [pow_succ, sq]; linarith
           _ = q b := by simp [q, show ¬ b < 2 by omega, show b ≠ 2 by omega]
  have qn (n : ℕ) : 0 ≤ q n := by unfold q; split_ifs <;> norm_num
  have opt : a = rootRate q := by
    apply le_antisymm
    · unfold rootRate; refine le_csInf ?_ ?_
      · exact ⟨_, 1, by simp, rfl⟩
      rintro _ ⟨b, hb, rfl⟩
      have ne : b ≠ 0 := Nat.ne_of_gt hb
      have H := Real.rpow_le_rpow (pow_nonneg ha _) (pw b hb) (by positivity : 0 ≤ (b : ℝ)⁻¹)
      simpa [← Real.rpow_natCast_mul, ha, ne] using H
    · unfold rootRate; refine csInf_le ?_ ⟨2, by decide, ?_⟩
      · exact ⟨0, fun _ ⟨i, _, e⟩ ↦ e ▸ Real.rpow_nonneg (qn i) _⟩
      · norm_num [q, a]
  have hbest : q 2 ^ (2 : ℝ)⁻¹ = rootRate q := by simpa [q, a] using opt
  simpa [q] using deadlineTail_mul_of_best_period q qn (b := 2) (by decide) hbest m

end MathlibExtTest.RestartDeadline
