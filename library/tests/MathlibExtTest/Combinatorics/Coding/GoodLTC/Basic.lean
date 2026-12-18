/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Data.ZMod.Defs
public import MathlibExt.Combinatorics.Coding.GoodLTC.Basic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Tests for the objects of the left-right Cayley expander code

A concrete labelled symmetric generating family with a repeated label, its expansion constant, a
binary code, and a nonzero word of the square code: the hypotheses of the rate and distance
theorem are satisfiable with a nonzero square code, and the definitions are not vacuous. The family
is not a good enough expander for local testability with a nonzero code; the testability tests use
another family.
-/

open MathlibExt.Combinatorics.GoodLTC

namespace MathlibExtTest.Combinatorics.Coding.GoodLTC.Basic

/-- The family `(+1, -1, +1, -1)` in the cyclic group of order `3`, written multiplicatively,
with inverse labels `0 ↔ 1` and `2 ↔ 3`. The label `+1` is repeated. -/
def cyc3 : SymmGen (Multiplicative (ZMod 3)) 4 where
  gen := ![.ofAdd 1, .ofAdd 2, .ofAdd 1, .ofAdd 2]
  invLabel := ![1, 0, 3, 2]
  invLabel_invLabel := by decide
  invLabel_ne := by decide
  gen_invLabel := by decide
  gen_ne_one := by decide

/-- Repetitions are allowed: labels `0` and `2` carry the same element. -/
example : cyc3.gen 0 = cyc3.gen 2 := rfl

/-- Re-rooting at the left neighbor moves the root to `gen i * g` and replaces `i` by its inverse
label `invLabel i`. -/
example : cyc3.flipL (1, 0, 2) = (.ofAdd 1, 1, 2) := by decide

/-- Re-rooting at the right neighbor moves the root to `g * gen j` and replaces `j` by its inverse
label `invLabel j`. -/
example : cyc3.flipR (1, 0, 2) = (.ofAdd 1, 0, 3) := by decide

/-- On sums of a function over the three group elements. -/
private theorem sum_cyc3 (f : Multiplicative (ZMod 3) → ℝ) :
    ∑ g, f g = f 1 + f (.ofAdd 1) + f (.ofAdd 2) := by
  have hu : (Finset.univ : Finset (Multiplicative (ZMod 3))) = {1, .ofAdd 1, .ofAdd 2} := by
    decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    add_assoc]

private theorem m11 : (.ofAdd 1 : Multiplicative (ZMod 3)) * .ofAdd 1 = .ofAdd 2 := by decide
private theorem m12 : (.ofAdd 1 : Multiplicative (ZMod 3)) * .ofAdd 2 = 1 := by decide
private theorem m21 : (.ofAdd 2 : Multiplicative (ZMod 3)) * .ofAdd 1 = 1 := by decide
private theorem m22 : (.ofAdd 2 : Multiplicative (ZMod 3)) * .ofAdd 2 = .ofAdd 1 := by decide

/-- The Cayley graph of `cyc3` is a two-sided `1 / 2`-expander: for `∑ f = 0`,
`(M f)(g) = 2 (f (g + 1) + f (g - 1)) = -2 f g`, so `‖M f‖ = 2 ‖f‖ = (1 / 2) · 4 · ‖f‖`. -/
theorem cyc3_isExpander : cyc3.IsExpander (1 / 2) := by
  intro f hf
  rw [sum_cyc3] at hf
  simp only [sum_cyc3, Fin.sum_univ_four, cyc3, Matrix.cons_val, mul_one, m11, m12, m21, m22]
  refine le_of_eq ?_
  linear_combination (4 * (f 1 + f (.ofAdd 1) + f (.ofAdd 2))) * hf

/-- The constant `1 / 2` is optimal: `cyc3` is not a `1 / 4`-expander, as the function
`(0, 1, -1)` shows. -/
example : ¬ cyc3.IsExpander (1 / 4) := by
  intro h
  have := h (fun g => if g = .ofAdd 1 then 1 else if g = .ofAdd 2 then -1 else 0)
    (by rw [sum_cyc3]; norm_num [show (1 : Multiplicative (ZMod 3)) ≠ .ofAdd 1 by decide,
      show (1 : Multiplicative (ZMod 3)) ≠ .ofAdd 2 by decide,
      show (2 : ZMod 3) ≠ 1 by decide])
  simp only [sum_cyc3, Fin.sum_univ_four, cyc3, Matrix.cons_val, mul_one, m11, m12, m21,
    m22] at this
  norm_num [show (1 : Multiplicative (ZMod 3)) ≠ .ofAdd 1 by decide,
    show (1 : Multiplicative (ZMod 3)) ≠ .ofAdd 2 by decide,
    show (2 : ZMod 3) ≠ 1 by decide, show (1 : ZMod 3) ≠ 2 by decide] at this

/-- The binary repetition code of length `4`, spanned by the all-ones word. -/
noncomputable def rep4 : Submodule (ZMod 2) (Fin 4 → ZMod 2) :=
  Submodule.span (ZMod 2) {fun _ => 1}

/-- The repetition code has relative distance `1`: its only nonzero word has weight `4`. -/
theorem rep4_relDistAtLeast : RelDistAtLeast rep4 1 := by
  intro c hc hc0
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hc
  have ha : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  rcases ha a with rfl | rfl
  · exact absurd (zero_smul _ _) hc0
  · have : hammingNorm (fun _ : Fin 4 => (1 : ZMod 2)) = 4 := by decide
    rw [one_smul, this]
    norm_num

/-- The all-ones word on squares lies in the square code of the repetition code. -/
theorem one_mem_squareCode_rep4 : (fun _ => 1) ∈ cyc3.squareCode rep4 := by
  have h1 : (fun _ : Fin 4 => (1 : ZMod 2)) ∈ rep4 := Submodule.subset_span rfl
  exact fun _ => ⟨fun _ => h1, fun _ => h1⟩

/-- The all-ones word on squares is nonzero, so the square code of the repetition code is not
the zero code. -/
theorem one_ne_zero_squareCode : (fun _ => 1 : cyc3.Square → ZMod 2) ≠ 0 :=
  fun h => absurd (congrFun h (cyc3.mkSquare 1 0 0)) (by decide)

end MathlibExtTest.Combinatorics.Coding.GoodLTC.Basic

end
