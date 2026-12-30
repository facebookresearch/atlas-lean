/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.CumulativeReinforcement
public import MathlibExt.Probability.Distributions.PolyaUrn
import Mathlib.Tactic

/-! # Tests for cumulative reinforcement

The examples take a responder in the ultimatum game with the propensities $5$ and $5$, offered
$1/10$, which it earns by accepting, against $0$ by rejecting: its expected probability of
accepting changes by exactly $1/404$ in the first round, never decreases, and is at most
$1/2 + t/400$ after $t$ rounds. With the payoffs $2$ and $1$ from the propensities $1$ and $1$ the
first change is $1/24$. With equal payoffs $1$ and integer propensities $b, w \ge 1$, the expected
probability equals the mean share $k/(b + w + t)$ of the first colour in the Pólya urn after $t$
draws; this last example takes the integers $b, w \ge 1$ and $t$ as variables. Every other
hypothesis is proved. -/

open Finset MathlibExt.GameTheory.CumulativeReinforcement

namespace MathlibExtTest.GameTheory.CumulativeReinforcement

/-- A responder with the propensities $5$ and $5$ offered $1/10$: the first change of its expected
probability of accepting is $1/404$, at most $1/400$. -/
example : expectedChoiceProb (1 / 10) 0 1 5 5 - expectedChoiceProb (1 / 10) 0 0 5 5 = 1 / 404 ∧
    (1 / 404 : ℝ) ≤ 1 / 400 := by
  refine ⟨?_, by norm_num⟩
  rw [expectedChoiceProb_one_sub_zero (by norm_num) le_rfl (by norm_num) (by norm_num)]
  norm_num

/-- The same responder: after $t$ rounds its expected probability of accepting is at least $1/2$,
does not decrease, and is at most $1/2 + t/400$. -/
example (t : ℕ) : 1 / 2 ≤ expectedChoiceProb (1 / 10) 0 t 5 5 ∧
    expectedChoiceProb (1 / 10) 0 t 5 5 ≤ expectedChoiceProb (1 / 10) 0 (t + 1) 5 5 ∧
    expectedChoiceProb (1 / 10) 0 t 5 5 ≤ 1 / 2 + t / 400 := by
  have hmono := fun s => (expectedChoiceProb_mono (a := 1 / 10) (b := 0) (by norm_num) le_rfl s
    (qa := 5) (qb := 5) (by norm_num) (by norm_num)).1 (by norm_num)
  refine ⟨?_, hmono t, ?_⟩
  · induction t with
    | zero => norm_num [expectedChoiceProb]
    | succ t ih => exact ih.trans (hmono t)
  · have := (expectedChoiceProb_le (a := 1 / 10) (b := 0) (by norm_num) le_rfl (by norm_num) t
      (qa := 5) (qb := 5) (by norm_num) (by norm_num)).2
    have e : (t : ℝ) * (1 / 10 - 0) / (4 * (5 + 5)) = t / 400 := by ring
    rw [e] at this
    norm_num at this ⊢
    linarith

/-- With the payoffs $2$ and $1$ from the propensities $1$ and $1$, the first change is $1/24$. -/
example : expectedChoiceProb 2 1 1 1 1 - expectedChoiceProb 2 1 0 1 1 = 1 / 24 := by
  rw [expectedChoiceProb_one_sub_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- With equal payoffs $1$ and integer propensities $b, w \ge 1$, the expected probability after
$t$ rounds is the mean share of the first colour in the Pólya urn after $t$ draws. -/
example (b w t : ℕ) (hb : 1 ≤ b) (hw : 1 ≤ w) :
    expectedChoiceProb 1 1 t b w = ∑ k ∈ range (b + t + 1),
      (k : ℝ) / (b + w + t : ℕ) * ProbabilityTheory.polyaUrnReal b w t k := by
  have hV := (expectedChoiceProb_mono (a := 1) (b := 1) (by norm_num) (by norm_num) t
    (qa := b) (qb := w) (by exact_mod_cast hb) (by exact_mod_cast hw)).2.2 rfl
  have hsum := ProbabilityTheory.sum_mul_polyaUrnReal (b := b) (w := w)
    (by omega) t
  have hN : ((b + w + t : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hV]
  simp only [div_mul_eq_mul_div, ← sum_div, hsum]
  push_cast
  field_simp

end MathlibExtTest.GameTheory.CumulativeReinforcement
