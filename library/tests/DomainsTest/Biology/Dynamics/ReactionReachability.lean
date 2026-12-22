/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.GeneExpressionReachability
import Domains.Biology.Dynamics.DeficiencyZero.API
import Mathlib.Tactic.FinCases

/-! # Tests of ordered firing, reversibility, and the zero-population boundary -/

open ReactionNetworkAlgebra ReactionNetworkAlgebra.Network
open MathlibExt.Biology.Dynamics.ComplexBalanced

-- Translation is disabled with no RNA, even though its net gain is nonnegative.
example (k : ℕ) : ¬ ∃ z, (pair GeneExpression.network 1).Fires ![0, k] z := by
  rintro ⟨z, hz⟩
  have h : 1 ≤ 0 := ((ReactionPair.fires_iff ..).mp hz).1 0
  omega

-- Producing RNA first makes translation possible, including at the all-zero boundary.
example : Reaches GeneExpression.network ![0, 0] ![0, 7] := GeneExpression.reaches_all ..

-- Reuse the existing complex-graph implication, then pass from that graph to state reachability.
example {S ρ : Type*} (N : ReactionNetwork S ρ)
    (h : ∀ j, ∃ k, N.src k = N.prod j ∧ N.prod k = N.src j) : Essential N :=
  essential_of_weaklyReversible N (ReactionNetwork.isWeaklyReversible_of_reversible h)

-- The order of the listed jumps matters even when both orders have the same net gain.
example (rate : Fin 4 → (Fin 2 → ℕ) → ℝ)
    (h : ∀ j x, 0 < rate j x ↔ GeneExpression.network.src j ≤ x) :
    Active GeneExpression.network rate [0, 1] 0 ∧
      ¬ Active GeneExpression.network rate [1, 0] 0 := by
  simp only [active_iff GeneExpression.network rate h]
  constructor
  · intro i
    fin_cases i <;> decide
  · intro he
    have : 1 ≤ 0 := he 0
    omega

-- A zero-step path, but no nontrivial change, is possible in a network with no reactions.
example (x z : Unit → ℕ) : Reaches (⟨Empty.elim, Empty.elim⟩ : ReactionNetwork Unit Empty) x z ↔
    x = z := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ he _ => exact he.elim fun j _ => j.elim
  · rintro rfl
    exact .refl
