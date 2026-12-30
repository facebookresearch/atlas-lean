/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.SelfishExperts
import MathlibExt.GameTheory.BrierLoss
import Mathlib.Tactic

/-!
# Tests for experts who choose what they report

* For two outcomes and the report $(1 - p, p)$, half the categorical Brier loss is the squared
  error $(p - y)^2$, so the factor $1 - \eta (p - y)^2$ is $1 - (\eta/2) B$.
* For $\eta > 0$ and any finite set of outcomes, the honest report is the unique report with the
  largest expected factor $1 - (\eta/2) B$, from the strict properness of the Brier score; at the
  belief $(1/3, 2/3)$ the report $(0, 1)$ does strictly worse.
* For a report $p \in [0, 1]$, the absolute error $|p - y|$ is $1 - q(y)$ with $q = (1 - p, p)$.
  For $\eta > 0$ the honest report need not have the largest expected factor $1 - \eta (1 - q(y))$,
  from the failure of properness of the linear scoring rule; at the belief $1/4$ in the outcome $1$
  and $\eta = 1/10$, the report $0$ has the expected factor $39/40$, more than the $77/80$ of the
  honest report.
* With $2$ experts and $\eta = 1/2$, every horizon gives
  $M \log (8/7) \le L \log 2 + \log 2$.
* One expert reporting $1/2$ against the outcomes $0$: no bound $M \le 3L + C$ holds for every
  horizon.
* At $\eta = 1/2$ the factor of the bound lies between $4$ and $8$.

The examples on incentives assume $\eta > 0$ and probability vectors as belief and report, and the
example on mistakes assumes reports in $[0, 1]$; every other hypothesis is proved.
-/

open Finset
open Cslib.MachineLearning.PolynomialWeights Cslib.MachineLearning.SelfishExperts
open MathlibExt.GameTheory.ProperScoring
open MathlibExt.GameTheory.Regret (IsSimplex isSimplex_iff)

namespace CSLibExtTest.MachineLearning.SelfishExperts

-- Half the categorical Brier loss of the report `(1 - p, p)` is the squared error.
example (p : ℝ) (y : Fin 2) : brierLoss ![1 - p, p] y / 2 = (p - ((y : ℕ) : ℝ)) ^ 2 := by
  rw [brierLoss_binary]
  fin_cases y
  · simp
  · simp
    ring

-- The factor `1 - (η/2) B` is a positive rescaling of the Brier score plus a constant.
private theorem isStrictlyProper_factor (X : Type*) [Fintype X] [DecidableEq X] {η : ℝ}
    (hη : 0 < η) : IsStrictlyProper X (fun r y => 1 - η / 2 * brierLoss r y) := by
  have h := (isStrictlyProper_neg_brierLoss X).affine (b := η / 2) (by positivity) (fun _ => 1)
  have e : (fun (r : X → ℝ) y => η / 2 * -brierLoss r y + 1) =
      fun r y => 1 - η / 2 * brierLoss r y := by
    funext r y
    ring
  rwa [e] at h

-- The honest report is the unique report with the largest expected factor `1 - (η/2) B`.
example {X : Type*} [Fintype X] [DecidableEq X] {η : ℝ} (hη : 0 < η) {β q : X → ℝ}
    (hβ : IsSimplex β) (hq : IsSimplex q) :
    ∑ y, β y * (1 - η / 2 * brierLoss q y) ≤ ∑ y, β y * (1 - η / 2 * brierLoss β y) ∧
      (∑ y, β y * (1 - η / 2 * brierLoss q y) = ∑ y, β y * (1 - η / 2 * brierLoss β y) →
        q = β) :=
  ⟨(isStrictlyProper_factor X hη).1 β q hβ hq, (isStrictlyProper_factor X hη).2 β q hβ hq⟩

-- At the belief `(1/3, 2/3)` the report `(0, 1)` has a strictly smaller expected factor.
example : ∑ y, ![1 / 3, 2 / 3] y * (1 - (1 / 10 : ℝ) / 2 * brierLoss ![0, 1] y) <
    ∑ y, ![1 / 3, 2 / 3] y * (1 - (1 / 10 : ℝ) / 2 * brierLoss ![1 / 3, 2 / 3] y) := by
  have hβ : IsSimplex (![1 / 3, 2 / 3] : Fin 2 → ℝ) := by
    rw [isSimplex_iff]; refine ⟨?_, ?_⟩
    · intro a; fin_cases a <;> norm_num
    · norm_num [Fin.sum_univ_two]
  have hq : IsSimplex (![0, 1] : Fin 2 → ℝ) := by
    rw [isSimplex_iff]; refine ⟨?_, ?_⟩
    · intro a; fin_cases a <;> norm_num
    · norm_num [Fin.sum_univ_two]
  have h := isStrictlyProper_factor (Fin 2) (by norm_num : (0 : ℝ) < 1 / 10)
  refine lt_of_le_of_ne (h.1 _ _ hβ hq) fun he => ?_
  have := congrFun (h.2 _ _ hβ hq he) 0
  norm_num at this

-- The absolute error of a report `p ∈ [0, 1]` is `1 - q y` for `q = (1 - p, p)`.
example (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (y : Fin 2) :
    1 - ![1 - p, p] y = |p - ((y : ℕ) : ℝ)| := by
  fin_cases y
  · simp [abs_of_nonneg hp.1]
  · simp [abs_of_nonpos (by linarith [hp.2] : p - 1 ≤ 0)]

-- With the factor `1 - η (1 - q y)` the honest report need not have the largest expected factor.
example {η : ℝ} (hη : 0 < η) :
    ¬ ∀ β q : Fin 2 → ℝ, IsSimplex β → IsSimplex q →
      ∑ y, β y * (1 - η * (1 - q y)) ≤ ∑ y, β y * (1 - η * (1 - β y)) := by
  have key : ∀ β r : Fin 2 → ℝ, ∑ y, β y = 1 → ∑ y, β y * (1 - η * (1 - r y)) =
      1 - η + η * expectedScore (Fin 2) (linearRule (Fin 2)) β r := by
    intro β r hβ
    simp only [expectedScore, linearRule, Fin.sum_univ_two] at hβ ⊢
    linear_combination (1 - η) * hβ
  intro h
  refine linearRule_notProper.1 fun β q hβ hq => ?_
  have := h β q hβ hq
  rw [key _ _ ((isSimplex_iff β).1 hβ).2, key _ _ ((isSimplex_iff β).1 hβ).2] at this
  nlinarith

-- At the belief `1/4` in the outcome `1` and `η = 1/10`: `77/80` (honest) and `39/40` (report 0).
example : ∑ y : Fin 2, (if y = 0 then (3 / 4 : ℝ) else 1 / 4) *
      (1 - 1 / 10 * (1 - if y = 0 then 3 / 4 else 1 / 4)) = 77 / 80 ∧
    ∑ y : Fin 2, (if y = 0 then (3 / 4 : ℝ) else 1 / 4) *
      (1 - 1 / 10 * (1 - if y = 0 then 1 else 0)) = 39 / 40 := by
  constructor <;> norm_num [Fin.sum_univ_two]

-- With 2 experts and `η = 1/2`: `M log (8/7) ≤ L log 2 + log 2`.
example {p : ℕ → Fin 2 → ℝ} (hp : ∀ t e, p t e ∈ Set.Icc (0 : ℝ) 1) (y : ℕ → Fin 2) (T : ℕ)
    (e : Fin 2) :
    let w := weight (1 / 2) (fun t j => (p t j - ((y t : ℕ) : ℝ)) ^ 2)
    (#{t ∈ range T | (if 1 / 2 * ∑ j, w t j ≤ ∑ j, w t j * p t j then 1 else 0) ≠ y t} : ℝ) *
        Real.log (8 / 7) ≤
      (∑ t ∈ range T, (p t e - ((y t : ℕ) : ℝ)) ^ 2) * Real.log 2 + Real.log 2 := by
  have h := card_mistakes_mul_log_le (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hp y T e
  norm_num at h ⊢
  exact h

-- One expert reporting `1/2` against the outcomes `0`: no bound `M ≤ 3 L + C`.
example (η C : ℝ) :
    let p : ℕ → Fin 1 → ℝ := fun _ _ => 1 / 2
    let y : ℕ → Fin 2 := fun _ => 0
    let w := weight η (fun t j => (p t j - ((y t : ℕ) : ℝ)) ^ 2)
    ¬ ∀ T, (#{t ∈ range T | (if 1 / 2 * ∑ j, w t j ≤ ∑ j, w t j * p t j then 1 else 0) ≠ y t} : ℝ) ≤
      3 * ∑ t ∈ range T, (p t 0 - ((y t : ℕ) : ℝ)) ^ 2 + C := by
  intro p y w h
  have := (card_mistakes_sharp η).2 3 C h
  norm_num at this

-- At `η = 1/2` the factor lies between 4 and 8.
example : 4 ≤ Real.log (1 / (1 - 1 / 2)) / Real.log (1 / (1 - 1 / 2 / 4)) ∧
    Real.log (1 / (1 - 1 / 2)) / Real.log (1 / (1 - 1 / 2 / 4)) ≤ 8 := by
  have h := log_ratio_bounds.1 (1 / 2) ⟨by norm_num, by norm_num⟩
  norm_num at h ⊢
  exact h

end CSLibExtTest.MachineLearning.SelfishExperts
