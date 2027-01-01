/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.StoppingBadAttempts

/-!
# Tests for stopping attempts that a monitor predicts to fail

* One signal, success probability `1/2`, every attempt finished: the series `∑ (1/2)ⁿ` has the
  sum `2`, the cost per solution.
* The yes/no monitor with `α = β`: stopping the attempts with an alarm never lowers the cost.
* The yes/no monitor with `α = 0` and `β = 1`, `p = 1/10`, `s = 1/4`: the cost per solution is
  `13/4`, the least possible.
* A late weak monitor, `p = 1/2`, `s = 9/10`, `α = 1/5`, `β = 2/5`: the cost per solution is
  `97/40`, more than `2`.
* The monitor `p = 1/10`, `s = 1/4`, `α = 1/20`, `β = 4/5`: the cost per solution falls from `10`
  to `365/76`, and `β / α = 16` is above the threshold `37/27`.
* Three signals with weights `1/2, 1/4, 1/4` and success probabilities `0, 1/2, 1`, `s = 1/2`:
  finishing the last two signals has cost per solution `2`, the least among the rules with a
  positive success probability.
* Success probability `0` at every signal: every rule has success probability `0`.
-/

open Finset

open Cslib.MachineLearning.VerifiableRewards.StoppingBadAttempts

namespace CSLibExtTest.MachineLearning.VerifiableRewards.StoppingBadAttempts

/-! ### One signal -/

-- With one signal, success probability `1/2` and every attempt finished, the series of the mean
-- costs of the attempts has the sum `2`.
example (s : ℝ) :
    HasSum (fun n : ℕ ↦ (1 - (1 / 2 : ℝ)) ^ n * 1) 2 := by
  have h := (hasSum_cost_until_success (Z := Unit) (s := s) (w := fun _ ↦ 1)
    (r := fun _ ↦ 1 / 2) (fun _ ↦ zero_le_one) (by simp) (fun _ ↦ by norm_num) univ).2.2
    (by simp [successProb])
  have hc : attemptCost s (fun _ : Unit ↦ (1 : ℝ)) univ = 1 := by simp [attemptCost]
  have hg : successProb (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ 1 / 2) univ = 1 / 2 := by
    simp [successProb]
  rw [hc, hg, costPerSolution, hc, hg] at h
  convert h using 1
  norm_num

/-! ### The yes/no monitor -/

-- With `α = β`, stopping the attempts with an alarm never gives a cost per solution below `1/p`.
example {p α s : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hα : 0 ≤ α) (hα1 : α < 1) (hs : 0 ≤ s) :
    let f := α * p + α * (1 - p)
    let w : Bool → ℝ := fun z ↦ if z then f else 1 - f
    let r : Bool → ℝ := fun z ↦ if z then α * p / f else (1 - α) * p / (1 - f)
    ¬ costPerSolution s w r {false} < 1 / p := by
  intro f w r h
  have h' := (costPerSolution_alarm (s := s) hp hp1 hα hα1 hα hα1.le).2.2.1.1 h
  nlinarith

-- With `α = 0` and `β = 1`, `p = 1/10` and `s = 1/4`, the cost per solution is `13/4`, the
-- least value over the yes/no monitors.
example :
    let p : ℝ := 1 / 10
    let s : ℝ := 1 / 4
    let f := 0 * p + 1 * (1 - p)
    let w : Bool → ℝ := fun z ↦ if z then f else 1 - f
    let r : Bool → ℝ := fun z ↦ if z then 0 * p / f else (1 - 0) * p / (1 - f)
    costPerSolution s w r {false} = 13 / 4 ∧
      ∀ α β : ℝ, 0 ≤ α → α < 1 → β ≤ 1 →
        13 / 4 ≤ (s + (1 - s) * (1 - (α * p + β * (1 - p)))) / (p * (1 - α)) := by
  intro p s f w r
  have h := (costPerSolution_alarm (p := p) (α := 0) (β := 1) (s := s) (by norm_num)
    (by norm_num) le_rfl (by norm_num) (by norm_num) le_rfl).2.1
  refine ⟨h.trans (by norm_num [p, s, f]), fun α β hα hα1 hβ1 ↦ ?_⟩
  have := (costPerSolution_alarm_ge (p := p) (s := s) (by norm_num) (by norm_num) hα hα1 hβ1
    (by norm_num) (by norm_num)).1
  calc (13 / 4 : ℝ) = (s + (1 - s) * p) / p := by norm_num [p, s]
    _ ≤ _ := this

-- A late weak monitor, `p = 1/2`, `s = 9/10`, `α = 1/5`, `β = 2/5`: stopping the attempts with an
-- alarm gives the cost per solution `97/40`, more than the cost `2` of finishing every attempt.
example :
    let p : ℝ := 1 / 2
    let s : ℝ := 9 / 10
    let α : ℝ := 1 / 5
    let f := α * p + 2 / 5 * (1 - p)
    let w : Bool → ℝ := fun z ↦ if z then f else 1 - f
    let r : Bool → ℝ := fun z ↦ if z then α * p / f else (1 - α) * p / (1 - f)
    costPerSolution s w r {false} = 97 / 40 ∧ costPerSolution s w r univ = 2 := by
  intro p s α f w r
  have h := costPerSolution_alarm (p := p) (α := α) (β := 2 / 5) (s := s) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h.2.1.trans (by norm_num [p, s, α, f]), h.1.trans (by norm_num [p])⟩

-- The monitor `p = 1/10`, `s = 1/4`, `α = 1/20`, `β = 4/5`: the cost per solution falls from `10`
-- to `365/76`, and `β / α = 16` is above the threshold `37/27`.
example :
    let p : ℝ := 1 / 10
    let s : ℝ := 1 / 4
    let α : ℝ := 1 / 20
    let β : ℝ := 4 / 5
    let f := α * p + β * (1 - p)
    let w : Bool → ℝ := fun z ↦ if z then f else 1 - f
    let r : Bool → ℝ := fun z ↦ if z then α * p / f else (1 - α) * p / (1 - f)
    costPerSolution s w r univ = 10 ∧ costPerSolution s w r {false} = 365 / 76 ∧
      1 + s / ((1 - s) * (1 - p)) = 37 / 27 ∧ β / α = 16 := by
  intro p s α β f w r
  have h := costPerSolution_alarm (p := p) (α := α) (β := β) (s := s) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h.1.trans (by norm_num [p]), h.2.1.trans (by norm_num [p, s, α, β, f]),
    by norm_num [s, p], by norm_num [α, β]⟩

/-! ### Three signals -/

-- The weights of the three signals.
private noncomputable def w3 : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]

-- The success probabilities of the three signals.
private noncomputable def r3 : Fin 3 → ℝ := ![0, 1 / 2, 1]

-- Finishing the last two signals, with `s = 1/2`, has cost per solution `2`, the least among the
-- rules with a positive success probability.
example :
    costPerSolution (1 / 2) w3 r3 {1, 2} = 2 ∧
      ∀ K : Finset (Fin 3), 0 < successProb w3 r3 K → 2 ≤ costPerSolution (1 / 2) w3 r3 K := by
  have hC : costPerSolution (1 / 2) w3 r3 {1, 2} = 2 := by
    simp [costPerSolution, attemptCost, successProb, w3, r3]
    norm_num
  have hg : 0 < successProb w3 r3 {1, 2} := by
    simp [successProb, w3, r3]
    norm_num
  refine ⟨hC, fun K hK ↦ ?_⟩
  have h := ((costPerSolution_le_iff (s := 1 / 2) (by norm_num) (by norm_num)
    (fun z ↦ by fin_cases z <;> simp [w3])
    (fun z ↦ by fin_cases z <;> simp [r3]) hg).2.2 fun z hz ↦ by
      rw [hC]
      fin_cases z <;> simp [r3] <;> norm_num) K hK
  rwa [hC] at h

/-! ### No success -/

-- With success probability `0` at every signal, every rule has success probability `0`.
example {Z : Type*} (w : Z → ℝ) (K : Finset Z) : successProb w (fun _ ↦ 0) K = 0 := by
  simp [successProb]

end CSLibExtTest.MachineLearning.VerifiableRewards.StoppingBadAttempts
