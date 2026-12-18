/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.InversionSequencePatternSetsInvSeqAvoidGF010101102201210Catalan
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic

/-!
# Initial coefficients of the two Catalan avoidance series

Read degrees zero through five from the cleared series identity, then transfer them to the
second series using the equality in the same theorem.
-/

namespace MetaMathlibExt

open PowerSeries

private abbrev first : Set (Fin 3 → ℕ) :=
  {![0, 1, 0], ![1, 0, 1], ![1, 0, 2], ![2, 0, 1], ![2, 1, 0]}
private abbrev second : Set (Fin 3 → ℕ) :=
  {![0, 1, 1], ![1, 0, 1], ![1, 1, 0], ![2, 0, 1], ![2, 1, 0]}

private def initial (f : ℚ⟦X⟧) : Prop :=
  coeff 0 f = 0 ∧ coeff 1 f = 1 ∧ coeff 2 f = 2 ∧ coeff 3 f = 5 ∧
    coeff 4 f = 15 ∧ coeff 5 f = 50

example : initial (invSeqAvoidGF first) ∧ initial (invSeqAvoidGF second) := by
  obtain ⟨he, h⟩ := invSeqAvoidGF_010_101_102_201_210_catalan
  change invSeqAvoidGF first = invSeqAvoidGF second at he
  rw [← he, and_self]
  let f := invSeqAvoidGF first
  let c : ℚ⟦X⟧ := PowerSeries.mk fun n => (catalan n : ℚ)
  change (1 - X) * (2 - c) * f = X at h
  have h' : (f + f - c * f) - X * (f + f - c * f) = X := by linear_combination h
  have eqn (n : ℕ) := congrArg (coeff (R := ℚ) n) h'
  have h0 := eqn 0
  have h1 := eqn 1
  have h2 := eqn 2
  have h3 := eqn 3
  have h4 := eqn 4
  have h5 := eqn 5
  norm_num [coeff_succ_X_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, c, coeff_X, catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose] at h0 h1 h2 h3 h4 h5
  change initial f
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [coeff_zero_eq_constantCoeff]
    linarith
  all_goals linarith

end MetaMathlibExt
