/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.IteratedSurvivalGame
import Mathlib.Tactic.NormNum

/-!
# Tests for the iterated survival game

Check the moves of the switching strategies. Compute survival probabilities from the one-step
recursion of the joint state law, without the closed form: games of one step, which fix the
orientation of the survival table, and games of two and three steps with rational survival
probabilities, on both sides of `i = j`. Check the closed form and the formula against `S_0` at
the same values; show that when `a₀ = a²` the geometric sums cannot be replaced by the quotients
read with `x / 0 = 0`; and check that the survival probability against `S_0` does not depend on
`d`, while against `S_1` it does.
-/

namespace DomainsTest.Biology.Ecology.IteratedSurvivalGame

open Finset unitInterval
open Domains.Biology.Ecology.IteratedSurvivalGame

/- In a game of five steps, `S_2` cooperates in the first three steps and defects in the last
two. -/
example : (List.range 5).map (switchStrategy 5 2) = [.C, .C, .C, .D, .D] := by decide

/- `S_0` cooperates and `S_n` defects at every step of a game of `n` steps. -/
example (n k : ℕ) (hk : k < n) : switchStrategy n 0 k = .C ∧ switchStrategy n n k = .D := by
  simp [switchStrategy, hk]

/- In a game of one step, `S_0` against `S_0` survives with probability `a`, `S_1` against `S_0`
(defecting against a cooperator) with `c`, `S_0` against `S_1` with `b`, and `S_1` against `S_1`
with `d`. -/
example (a b c d a₀ : I) :
    survivalProb a b c d a₀ 1 0 0 = a ∧ survivalProb a b c d a₀ 1 1 0 = c ∧
      survivalProb a b c d a₀ 1 0 1 = b ∧ survivalProb a b c d a₀ 1 1 1 = d := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [survivalProb_eq_add, stateLaw_succ_both 0, stateLaw_succ_alone 0, stateLaw_zero_alone]
    simp [stateLaw, MeasureTheory.Measure.dirac_real_apply_of_mem, switchStrategy]
    ring

-- Rational survival probabilities: `a = 1/2`, `b = 2/5`, `c = 3/4`, `d = 1/4`, `a₀ = 1/5`, and a
-- second value `d = 3/5`.
private noncomputable def qa : I := ⟨1 / 2, by norm_num, by norm_num⟩
private noncomputable def qb : I := ⟨2 / 5, by norm_num, by norm_num⟩
private noncomputable def qc : I := ⟨3 / 4, by norm_num, by norm_num⟩
private noncomputable def qd : I := ⟨1 / 4, by norm_num, by norm_num⟩
private noncomputable def qd' : I := ⟨3 / 5, by norm_num, by norm_num⟩
private noncomputable def qa₀ : I := ⟨1 / 5, by norm_num, by norm_num⟩

@[simp] private lemma coe_qa : (qa : ℝ) = 1 / 2 := rfl
@[simp] private lemma coe_qb : (qb : ℝ) = 2 / 5 := rfl
@[simp] private lemma coe_qc : (qc : ℝ) = 3 / 4 := rfl
@[simp] private lemma coe_qd : (qd : ℝ) = 1 / 4 := rfl
@[simp] private lemma coe_qd' : (qd' : ℝ) = 3 / 5 := rfl
@[simp] private lemma coe_qa₀ : (qa₀ : ℝ) = 1 / 5 := rfl

/- `S_1` against `S_0` in two steps: both survive the step `CC` with probability `a² = 1/4`, and
the individual survives it alone with probability `a (1 - a) = 1/4`; in the step `DC` it then
survives with probability `c = 3/4` with its partner and `a₀ = 1/5` alone, so
`A(S_1; S_0) = 1/4 · 3/4 + 1/4 · 1/5 = 19/80`. -/
example : survivalProb qa qb qc qd qa₀ 2 1 0 = 19 / 80 := by
  rw [survivalProb_eq_add, stateLaw_succ_both 1, stateLaw_succ_alone 1, stateLaw_succ_both 0,
    stateLaw_succ_alone 0, stateLaw_zero_alone]
  simp [stateLaw, MeasureTheory.Measure.dirac_real_apply_of_mem, switchStrategy]
  norm_num

/- Three steps, computed from the recursion: `A(S_2; S_0) = 71/800` (steps `CC`, `DC`, `DC`),
`A(S_2; S_1) = 41/800` (`CC`, `DC`, `DD`) and `A(S_1; S_2) = 27/800` (`CC`, `CD`, `DD`). -/
example : survivalProb qa qb qc qd qa₀ 3 2 0 = 71 / 800 ∧
    survivalProb qa qb qc qd qa₀ 3 2 1 = 41 / 800 ∧
    survivalProb qa qb qc qd qa₀ 3 1 2 = 27 / 800 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [survivalProb_eq_add, stateLaw_succ_both 2, stateLaw_succ_alone 2, stateLaw_succ_both 1,
      stateLaw_succ_alone 1, stateLaw_succ_both 0, stateLaw_succ_alone 0, stateLaw_zero_alone]
    simp [stateLaw, MeasureTheory.Measure.dirac_real_apply_of_mem, switchStrategy]
    norm_num

/- The closed form for `j ≥ i` at `n = 3`, `j = 2`, `i = 1` gives the same `41/800`. -/
example : survivalProb qa qb qc qd qa₀ 3 2 1 = 41 / 800 := by
  rw [(survivalProb_closed_form qa qb qc qd qa₀ (n := 3) (i := 1) (j := 2) (by norm_num)
    (by norm_num)).1 (by norm_num)]
  simp
  norm_num

/- The closed form for `j ≤ i` at `n = 3`, `j = 1`, `i = 2` gives the same `27/800`. -/
example : survivalProb qa qb qc qd qa₀ 3 1 2 = 27 / 800 := by
  rw [(survivalProb_closed_form qa qb qc qd qa₀ (n := 3) (i := 2) (j := 1) (by norm_num)
    (by norm_num)).2.1 (by norm_num)]
  simp
  norm_num

/- The formula against `S_0` at `n = 3`, `j = 2` gives the same `71/800`; here `a² = 1/4`,
`bc = 3/10` and `a₀ = 1/5` differ. -/
example : survivalProb qa qb qc qd qa₀ 3 2 0 = 71 / 800 := by
  rw [(survivalProb_closed_form qa qb qc qd qa₀ (n := 3) (i := 0) (j := 2) (by norm_num)
    (by norm_num)).2.2.1 (by norm_num) (by norm_num) (by norm_num)]
  norm_num

-- A loner probability equal to the pair survival probability `a² = 1/4`.
private noncomputable def qa₀' : I := ⟨1 / 4, by norm_num, by norm_num⟩

@[simp] private lemma coe_qa₀' : (qa₀' : ℝ) = 1 / 4 := rfl

/- With `a₀ = a² = 1/4`, `A(S_0; S_0)` in two steps is `a⁴ + a (1 - a) (a₀ + a²) = 3/16`, from
the recursion and from the closed form with its geometric sum `G_2(a₀, a²) = a₀ + a²`; the
quotient `(a₀² - a⁴) / (a₀ - a²)`, read with `x / 0 = 0`, would give `a⁴ = 1/16` instead. -/
example : survivalProb qa qb qc qd qa₀' 2 0 0 = 3 / 16 ∧
    (qa : ℝ) ^ (2 * 2) * ((qb : ℝ) * qc) ^ 0 * (qd : ℝ) ^ 0 +
        qa * (1 - qa) * (qa₀' : ℝ) ^ 0 * ∑ k ∈ range 2, (qa₀' : ℝ) ^ k * ((qa : ℝ) ^ 2) ^ (1 - k) =
      3 / 16 ∧
    (qa : ℝ) ^ (2 * 2) + qa * (1 - qa) * (((qa₀' : ℝ) ^ 2 - ((qa : ℝ) ^ 2) ^ 2) /
      ((qa₀' : ℝ) - (qa : ℝ) ^ 2)) = 1 / 16 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [survivalProb_eq_add, stateLaw_succ_both 1, stateLaw_succ_alone 1,
      stateLaw_succ_both 0, stateLaw_succ_alone 0, stateLaw_zero_alone]
    simp [stateLaw, MeasureTheory.Measure.dirac_real_apply_of_mem, switchStrategy]
    norm_num
  · simp [Finset.sum_range_succ]
    norm_num
  · norm_num

/- Against `S_0` the survival probability is the same for `d = 1/4` and `d = 3/5`. -/
example : survivalProb qa qb qc qd' qa₀ 3 2 0 = survivalProb qa qb qc qd qa₀ 3 2 0 :=
  (survivalProb_closed_form qa qb qc qd qa₀ (n := 3) (i := 0) (j := 2) (by norm_num)
    (by norm_num)).2.2.2 qd'

/- Against `S_1` it is not: `A(S_2; S_1) = 41/800` for `d = 1/4` but `31/400` for `d = 3/5`. -/
example : survivalProb qa qb qc qd' qa₀ 3 2 1 = 31 / 400 := by
  rw [survivalProb_eq_add, stateLaw_succ_both 2, stateLaw_succ_alone 2, stateLaw_succ_both 1,
    stateLaw_succ_alone 1, stateLaw_succ_both 0, stateLaw_succ_alone 0, stateLaw_zero_alone]
  simp [stateLaw, MeasureTheory.Measure.dirac_real_apply_of_mem, switchStrategy]
  norm_num

end DomainsTest.Biology.Ecology.IteratedSurvivalGame
