/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LinearBirthDeathTransitionForms
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Tests for the closed forms of the linear birth–death transition probabilities: for any real
$b$, $d$ and $t$, both forms give $p(2 \to 1, t) = 2\alpha(1-\alpha)(1-\beta)$, and from one
individual the form by surviving families gives `prob` at every positive size; at $b = 2$, $d = 1$
and $t = \ln 2$, where $e^{(b-d)t} = 2$, $A = 1/3$ and $B = 2/3$, both explicit forms give
$p(2 \to 1, t) = 4/27$; and at $b = 2$, $d = 1$, $\beta = (b/d)\,\alpha$ gives $\beta = 2\alpha$
for every real $t$. -/

@[expose] public section

namespace MathlibExtTest.Probability.LinearBirthDeathTransitionForms

open MathlibExt.Probability.LinearBirthDeath Finset

/-- Bailey's form at $n = 2$, $m = 1$. -/
example (b d t : ℝ) :
    transitionProb b d t 2 1 =
      2 * extinctionProb b d t * (1 - extinctionProb b d t) * (1 - geomRatio b d t) := by
  rw [transitionProb_eq_sum_choose_mul_choose b d t (by norm_num) 1]
  simp [sum_range_succ]
  ring

/-- The form by surviving families at $n = 2$, $m = 1$. -/
example (b d t : ℝ) :
    transitionProb b d t 2 1 =
      2 * extinctionProb b d t * (1 - extinctionProb b d t) * (1 - geomRatio b d t) := by
  rw [transitionProb_eq_sum_choose_mul_survivors b d t 2 le_rfl]
  simp

/-- From one individual, the form by surviving families gives `prob` at every positive size
$k + 1$. -/
example (b d t : ℝ) (k : ℕ) : transitionProb b d t 1 (k + 1) = prob b d t (k + 1) := by
  rw [transitionProb_eq_sum_choose_mul_survivors b d t 1 (by omega)]
  simp [prob]
  ring

/-- At $b = 2$, $d = 1$ and $t = \ln 2$, both explicit forms give $p(2 \to 1, t) = 4/27$. -/
example : transitionProb 2 1 (Real.log 2) 2 1 = 4 / 27 := by
  obtain ⟨h1, -⟩ := transitionProb_eq_of_ne 2 1 (Real.log 2) (by norm_num) (n := 2) (m := 1)
    (by norm_num) le_rfl
  rw [h1]
  have he : Real.exp ((2 - 1) * Real.log 2) = 2 := by
    rw [show (2 - 1 : ℝ) * Real.log 2 = Real.log 2 by ring, Real.exp_log (by norm_num)]
  simp only [he]
  simp [sum_range_succ]
  norm_num

example : transitionProb 2 1 (Real.log 2) 2 1 = 4 / 27 := by
  obtain ⟨-, h2⟩ := transitionProb_eq_of_ne 2 1 (Real.log 2) (by norm_num) (n := 2) (m := 1)
    (by norm_num) le_rfl
  rw [h2]
  have he : Real.exp ((2 - 1) * Real.log 2) = 2 := by
    rw [show (2 - 1 : ℝ) * Real.log 2 = Real.log 2 by ring, Real.exp_log (by norm_num)]
  simp only [he]
  simp
  norm_num

/-- At $b = 2$, $d = 1$ and every real $t$, `geomRatio` is twice `extinctionProb`. -/
example (t : ℝ) : geomRatio 2 1 t = 2 * extinctionProb 2 1 t := by
  rw [geomRatio_eq_div_mul_extinctionProb 2 1 t one_ne_zero]
  norm_num

end MathlibExtTest.Probability.LinearBirthDeathTransitionForms
