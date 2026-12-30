/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.LogBarrierBandit
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the bandit with the logarithmic barrier

* One arm: the regret of every policy is $0$.
* A best arm with total loss $0$: the regret with $\eta = 1$ is at most $2 (k - 1) \log T + 2$.
* Two arms, $\eta = 3/4$: the first law is $(1/2, 1/2)$; for the estimates $(2, 0)$ the normalizer
  is $2$ and the law is $(1/3, 2/3)$; on the table with the losses $(1, 0)$ and then $(0, 1)$ the
  expected loss is $13/12$ and the regret is $1/12$.
-/

namespace CSLibExtTest.MachineLearning.Bandit.LogBarrier

open Finset Cslib.MachineLearning.Bandit.Adversarial
  Cslib.MachineLearning.Bandit.Adversarial.LogBarrier

/-- **One arm.** With one arm the regret of every policy is $0$. -/
theorem one_arm {T : ℕ} (π : Policy 1) (y : Fin T → Fin 1 → ℝ) : lossRegret π y = 0 := by
  have hconst : (fun a : Fin T → Fin 1 ↦ ∑ t, y t (a t)) = fun _ ↦ ∑ t, y t 0 := by
    funext a
    exact sum_congr rfl fun t _ => by rw [Subsingleton.elim (a t) 0]
  rw [lossRegret, hconst, PMF.expect_const]
  have : univ.inf' univ_nonempty (fun i : Fin 1 ↦ ∑ t, y t i) = ∑ t, y t 0 :=
    le_antisymm (inf'_le _ (mem_univ 0)) (le_inf' _ _ fun i _ => by rw [Subsingleton.elim i 0])
  rw [this, sub_self]

/-- **A best arm with total loss $0$.** For $k \ge 1$ arms, losses in $[0, 1]$ and an arm whose
total loss is $0$, the regret with $\eta = 1$ is at most $2 (k - 1) \log T + 2$. -/
theorem zero_best_loss {k T : ℕ} [NeZero k] {y : Fin T → Fin k → ℝ}
    (hy : ∀ t i, 0 ≤ y t i ∧ y t i ≤ 1) {j : Fin k} (hj : ∑ t, y t j = 0) :
    lossRegret (logBarrier 1) y ≤ 2 * (k - 1) * Real.log T + 2 := by
  have hm : univ.inf' univ_nonempty (fun i ↦ ∑ t, y t i) = 0 :=
    le_antisymm (hj ▸ inf'_le _ (mem_univ j))
      (le_inf' _ _ fun i _ => sum_nonneg fun t _ => (hy t i).1)
  have h := (lossRegret_le hy).1 1 one_pos le_rfl
  rw [hm] at h
  linarith

/-! ### Two arms -/

-- The normalizer of the estimates `(2, 0)` with the rate `3/4` is `2`.
private theorem normalizer_two_zero : normalizer (3 / 4) ![(2 : ℝ), 0] = 2 := by
  have h := barrierProb_spec (k := 2) (by norm_num : (0 : ℝ) < 3 / 4) ![(2 : ℝ), 0]
  refine h.1.unique h.2.1 ⟨fun i => by fin_cases i <;> norm_num, ?_⟩
  rw [Fin.sum_univ_two]
  norm_num

-- The normalizer of the estimates `(0, 0)` with the rate `3/4` is `8/3`.
private theorem normalizer_zero : normalizer (3 / 4) (0 : Fin 2 → ℝ) = 8 / 3 := by
  have h := (barrierProb_spec (k := 2) (by norm_num : (0 : ℝ) < 3 / 4) 0)
  refine h.1.unique h.2.1 ⟨fun i => by norm_num, ?_⟩
  rw [Fin.sum_univ_two]
  norm_num

/-- **The laws of the first two rounds.** With two arms and $\eta = 3/4$, the first law is
$(1/2, 1/2)$, and with the estimates $(2, 0)$ the law is $(1/3, 2/3)$. -/
theorem two_arms_laws :
    barrierProb (3 / 4) (0 : Fin 2 → ℝ) 0 = 1 / 2 ∧ barrierProb (3 / 4) (0 : Fin 2 → ℝ) 1 = 1 / 2 ∧
    barrierProb (3 / 4) ![(2 : ℝ), 0] 0 = 1 / 3 ∧ barrierProb (3 / 4) ![(2 : ℝ), 0] 1 = 2 / 3 := by
  simp only [barrierProb, normalizer_zero, normalizer_two_zero]
  norm_num

/-- **The table with the losses $(1, 0)$ and then $(0, 1)$.** -/
def table : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]

/-- **The regret on the table.** With $\eta = 3/4$, the expected loss is $13/12$ and the regret
is $1/12$. -/
theorem two_arms_regret :
    (actionLaw (logBarrier (3 / 4)) table).expect (fun a ↦ ∑ t, table t (a t)) = 13 / 12 ∧
    lossRegret (logBarrier (3 / 4)) table = 1 / 12 := by
  have hη : (0 : ℝ) < 3 / 4 := by norm_num
  have hE : (actionLaw (logBarrier (3 / 4)) table).expect (fun a ↦ ∑ t, table t (a t)) =
      13 / 12 := by
    rw [expect_actionLaw_succ, expect_actionLaw_succ, actionLaw_zero, PMF.expect,
      PMF.toMeasure_pure, MeasureTheory.integral_dirac]
    simp only [expect_logBarrier hη, Fin.sum_univ_two]
    have e0 : ∀ h : Fin 0 → Fin 2 × ℝ, barrierEst (3 / 4 : ℝ) 0 h = 0 := fun _ => rfl
    have e1 : ∀ h : Fin 1 → Fin 2 × ℝ, barrierEst (3 / 4 : ℝ) 1 h =
        fun j => if j = (h 0).1 then (h 0).2 / barrierProb (3 / 4) 0 j else 0 := by
      intro h
      funext j
      simp only [barrierEst, zero_add, Pi.zero_apply]
      rfl
    obtain ⟨p0, p1, q0, q1⟩ := two_arms_laws
    have s1 : ∀ (p : Fin 0 → Fin 2) (a0 : Fin 2) (i : Fin 1),
        (Fin.snoc p a0 : Fin 1 → Fin 2) i = a0 := by
      intro p a0 i
      fin_cases i
      rfl
    have s2 : ∀ (b : Fin 1 → Fin 2) (a1 : Fin 2),
        (Fin.snoc b a1 : Fin 2 → Fin 2) = ![b 0, a1] := by
      intro b a1
      funext i
      fin_cases i <;> rfl
    have hE1 : ∀ b : Fin 1 → Fin 2, barrierEst (3 / 4) 1 (history (Fin.init table) b) =
        if b 0 = 0 then ![(2 : ℝ), 0] else 0 := by
      intro b
      rw [e1]
      funext j
      have hb : b 0 = 0 ∨ b 0 = 1 := by
        rcases Fin.exists_fin_two.1 ⟨b 0, rfl⟩ with h | h <;> simp [h]
      rcases hb with hb | hb <;> fin_cases j <;> simp [history_apply, hb, table, p0, Fin.init]
    simp only [e0, s2, hE1, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [s1, p0, p1, table, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      ↓reduceIte]
    norm_num [q0, q1, p1]
  refine ⟨hE, ?_⟩
  rw [lossRegret, hE]
  have : univ.inf' univ_nonempty (fun i : Fin 2 ↦ ∑ t, table t i) = 1 := by
    apply le_antisymm
    · exact (inf'_le _ (mem_univ 0)).trans_eq (by simp [table, Fin.sum_univ_two])
    · exact le_inf' _ _ fun i _ => by fin_cases i <;> simp [table, Fin.sum_univ_two]
  rw [this]
  norm_num

end CSLibExtTest.MachineLearning.Bandit.LogBarrier
