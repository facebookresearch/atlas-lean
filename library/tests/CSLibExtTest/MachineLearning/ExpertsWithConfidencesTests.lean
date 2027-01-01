/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.ExpertsWithConfidences

/-!
# Tests for experts that are sometimes asleep

* For losses in $[0,1]$, unit initial weights, $\eta>0$ and all experts always awake, the usual
  regret bound of exponential weights, $\sum_{t < T} (\hat\ell_t - \ell_t(i)) \le \log N/\eta + \eta
  T/8$.
* Two experts awake in alternation: the learner's loss is the loss of the awake expert, and the
  regret against each expert on its rounds is $0$.
* Final intervals: for losses and confidences in $[0,1]$, unit weights and the tuned rate on one
  copy per expert and start $s<T$, confidence-weighted regret on each final interval is at most
  $\sqrt{T\log(NT)/2}$.
-/

open Finset Cslib.MachineLearning.ExpertsWithConfidences

namespace CSLibExtTest.MachineLearning.ExpertsWithConfidences

/-- **All experts awake.** When all experts are awake and losses lie in $[0,1]$, the learner with
unit initial weights and $\eta>0$ has regret at most $\log N/\eta + \eta T/8$ against each
expert. -/
theorem all_awake {N : ℕ} {η : ℝ} (hη : 0 < η) {ℓ : ℕ → Fin N → ℝ}
    (hℓ : ∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) (T : ℕ) (i : Fin N) :
    ∑ t ∈ range T, (learnerLoss η (fun _ => 1) (fun _ _ => 1) ℓ t - ℓ t i) ≤
      Real.log N / η + η * T / 8 := by
  have h := (sleeping_experts_regret hη (fun _ => one_pos) (c := fun _ _ => 1)
    (fun _ _ => ⟨zero_le_one, le_rfl⟩) hℓ).1 T i
  simpa using h

/-- The confidences of two experts awake in alternation: expert `0` in the even rounds, expert `1`
in the odd rounds. -/
def alternate (t : ℕ) : Fin 2 → ℝ := ![if Even t then 1 else 0, if Even t then 0 else 1]

/-- **Two experts awake in alternation.** When expert $0$ is awake exactly in the even rounds and
expert $1$ exactly in the odd rounds, the learner's loss in each round is the loss of the awake
expert, so its regret against each expert on that expert's rounds is $0$. -/
theorem alternation {η : ℝ} {ℓ : ℕ → Fin 2 → ℝ} (T : ℕ) :
    (∀ t, learnerLoss η (fun _ => 1) alternate ℓ t = if Even t then ℓ t 0 else ℓ t 1) ∧
    ∀ i : Fin 2, ∑ t ∈ range T, alternate t i *
      (learnerLoss η (fun _ => 1) alternate ℓ t - ℓ t i) = 0 := by
  have hpos : ∀ t j, 0 < sleepWeights η (fun _ => 1) alternate ℓ t j := by
    intro t
    induction t with
    | zero => intro j; exact one_pos
    | succ t ih => intro j; exact mul_pos (ih j) (Real.exp_pos _)
  have hL : ∀ t, learnerLoss η (fun _ => 1) alternate ℓ t = if Even t then ℓ t 0 else ℓ t 1 := by
    intro t
    have h0 := (hpos t 0).ne'
    have h1 := (hpos t 1).ne'
    simp only [learnerLoss, mixLoss, alternate, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    split_ifs
    · simp only [mul_zero, zero_mul, add_zero, mul_one]
      exact mul_div_cancel_left₀ _ h0
    · simp only [mul_zero, zero_mul, zero_add, mul_one]
      exact mul_div_cancel_left₀ _ h1
  refine ⟨hL, fun i => sum_eq_zero fun t _ => ?_⟩
  rw [hL t]
  fin_cases i <;> simp only [alternate] <;> split_ifs <;> simp

/-- **Final intervals.** With losses and confidences in $[0,1]$, give each of $N$ experts a
unit-weight copy per final interval $\{s,\dots,T-1\}$, $s<T$, retaining its confidence there and
zero elsewhere. At rate $\sqrt{8\log(NT)/T}$ (zero if $T=0$ or $NT\le1$), confidence-weighted regret
against each expert on each such interval is at most $\sqrt{T\log(NT)/2}$. -/
theorem final_intervals {ι : Type*} [Fintype ι] {T : ℕ} {c ℓ : ℕ → ι → ℝ}
    (hc : ∀ t i, 0 ≤ c t i ∧ c t i ≤ 1) (hℓ : ∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) :
    let R : Fin T → Finset ℕ := fun s => Ico (s : ℕ) T
    let c' : ℕ → ι × Fin T → ℝ := fun t p => c t p.1 * if t ∈ R p.2 then 1 else 0
    let ℓ' : ℕ → ι × Fin T → ℝ := fun t p => ℓ t p.1
    let η := √(8 * Real.log (Fintype.card ι * T) / T)
    ∀ (i : ι) (s : Fin T),
      ∑ t ∈ Ico (s : ℕ) T, c t i * (learnerLoss η (fun _ => 1) c' ℓ' t - ℓ t i) ≤
        √(T * Real.log (Fintype.card ι * T) / 2) := by
  intro R c' ℓ' η i s
  obtain ⟨-, h⟩ := sleeping_experts_subsets R hc hℓ
  have h2 := h i s
  have hset : (range T).filter (· ∈ R s) = Ico (s : ℕ) T := by
    ext t
    simp only [mem_filter, mem_range, R, mem_Ico]
    omega
  rwa [hset] at h2

end CSLibExtTest.MachineLearning.ExpertsWithConfidences
