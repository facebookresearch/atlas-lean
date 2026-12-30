/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LargerOfTwoNumbers
import Mathlib.Tactic.NormNum

/-!
# Tests for ending with the larger of two unknown numbers

Exact values for two numbers fixed in advance, one shown by a fair coin:

* a threshold fixed at $0$ ends with $1$ for sure for the pair $-1 < 1$, and with probability
  $1/2$ for the pair $1 < 2$, which it does not separate;
* the rule that switches exactly when the shown number is at most $0$ ends with $1$ for sure for
  the pair $-1 < 1$;
* an exponential threshold of mean $1$ ends with the amount $2$ with probability
  $1/2 + (e^{-1} - e^{-2})/2$ for the amounts $1$ and $2$, and with $2 \log 2$ with probability
  $5/8$ for the amounts $\log 2$ and $2 \log 2$.

The examples assume a measurable coin $C$ with $P(C = \mathrm{true}) = 1/2$; for the switching rule,
a measurable variable $U$ independent of $C$ with $P(U < a) = a$ for every $a \in [0, 1]$; and for
the exponential threshold, a measurable variable $T$ independent of $C$ with the exponential law of
rate $1$. The threshold fixed at $0$ is a constant variable, independent of the coin, and the values
of the switching rule lie in $[0, 1]$; both are proved.
-/

namespace MathlibExtTest.Probability.LargerOfTwoNumbers

open MathlibExt.Probability.LargerOfTwoNumbers MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A threshold fixed at $0$ ends with $1$ for sure for the pair $-1 < 1$. -/
example {C : Ω → Bool} (hC : Measurable C) (hfair : P.real {ω | C ω = true} = 1 / 2) :
    P.real {ω | (if (0 : ℝ) < (if C ω then 1 else -1) then (if C ω then (1 : ℝ) else -1)
      else (if C ω then -1 else 1)) = 1} = 1 := by
  have h := threshold_win hC measurable_const (indepFun_const_right C (0 : ℝ)) hfair
    (by norm_num : (-1 : ℝ) < 1)
  simp only at h
  rw [h]
  have : {ω : Ω | (0 : ℝ) ∈ Set.Ico (-1 : ℝ) 1} = Set.univ := by
    ext ω
    simp
  rw [this, probReal_univ]
  norm_num

/-- A threshold fixed at $0$ ends with $2$ with probability $1/2$ for the pair $1 < 2$. -/
example {C : Ω → Bool} (hC : Measurable C) (hfair : P.real {ω | C ω = true} = 1 / 2) :
    P.real {ω | (if (0 : ℝ) < (if C ω then 2 else 1) then (if C ω then (2 : ℝ) else 1)
      else (if C ω then 1 else 2)) = 2} = 1 / 2 := by
  have h := threshold_win hC measurable_const (indepFun_const_right C (0 : ℝ)) hfair
    (by norm_num : (1 : ℝ) < 2)
  simp only at h
  rw [h]
  have : {ω : Ω | (0 : ℝ) ∈ Set.Ico (1 : ℝ) 2} = ∅ := by
    ext ω
    simp
  rw [this, measureReal_empty]
  norm_num

/-- The rule that switches exactly when the shown number is at most $0$ ends with $1$ for sure for
the pair $-1 < 1$. -/
example {C : Ω → Bool} {U : Ω → ℝ} (hC : Measurable C) (hU : Measurable U)
    (hind : IndepFun C U P) (hfair : P.real {ω | C ω = true} = 1 / 2)
    (hunif : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → P.real {ω | U ω < a} = a) :
    let s : ℝ → ℝ := fun z => if z ≤ 0 then 1 else 0
    P.real {ω | (if U ω < s (if C ω then 1 else -1) then (if C ω then (-1 : ℝ) else 1)
      else (if C ω then 1 else -1)) = 1} = 1 := by
  intro s
  have h := (switching_rule_win hC hU hind hfair hunif s
    (fun z => by simp only [s]; split_ifs <;> norm_num)
    (fun z => by simp only [s]; split_ifs <;> norm_num)).1 (-1) 1 (by norm_num)
  simp only at h
  rw [h]
  norm_num [s]

/-- An exponential threshold of mean $1$ ends with the amount $2$ with probability
$1/2 + (e^{-1} - e^{-2})/2$ for the amounts $1$ and $2$. -/
example {C : Ω → Bool} {T : Ω → ℝ} (hC : Measurable C) (hT : Measurable T)
    (hind : IndepFun C T P) (hfair : P.real {ω | C ω = true} = 1 / 2)
    (hexp : P.map T = expMeasure 1) :
    P.real {ω | (if T ω < (if C ω then 2 else 1) then (if C ω then (2 : ℝ) else 1)
      else (if C ω then 1 else 2)) = 2} = 1 / 2 + (Real.exp (-1) - Real.exp (-2)) / 2 := by
  have h := (exponential_threshold_envelopes hC hT hind hfair hexp one_pos).1
  norm_num at h ⊢
  exact h

/-- An exponential threshold of mean $1$ ends with the amount $2 \log 2$ with probability $5/8$
for the amounts $\log 2$ and $2 \log 2$. -/
example {C : Ω → Bool} {T : Ω → ℝ} (hC : Measurable C) (hT : Measurable T)
    (hind : IndepFun C T P) (hfair : P.real {ω | C ω = true} = 1 / 2)
    (hexp : P.map T = expMeasure 1) :
    P.real {ω | (if T ω < (if C ω then 2 * Real.log 2 else Real.log 2)
      then (if C ω then 2 * Real.log 2 else Real.log 2)
      else (if C ω then Real.log 2 else 2 * Real.log 2)) = 2 * Real.log 2} = 5 / 8 :=
  ((exponential_threshold_envelopes hC hT hind hfair hexp (Real.log_pos one_lt_two)).2.2).2 rfl

end MathlibExtTest.Probability.LargerOfTwoNumbers
