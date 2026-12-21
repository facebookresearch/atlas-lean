/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logic.HakenPigeonhole

/-!
# Tests for Haken's lower bound for the pigeonhole principle

This module exercises
`Cslib.Logic.LegacyPL.Pigeonhole.exists_exponential_resolution_lower_bound`: it builds an explicit
five-line refutation of the pigeonhole formula for two pigeons and one hole and applies the bound
to it, and it derives that refutation lengths of the pigeonhole formulas are unbounded.
-/

namespace CSLibExtTest.Logic.HakenPigeonhole

open Cslib.Logic.LegacyPL
open Cslib.Logic.LegacyPL.Pigeonhole
open Cslib.Logic.LegacyPL.RelativizedPigeonhole

/-- Pigeon `0` sits in hole `0`. -/
private def c₁ : CNFClause := [(pVar 0 0, true)]

/-- Pigeons `0` and `1` do not share hole `0`. -/
private def c₂ : CNFClause := [(pVar 0 0, false), (pVar 1 0, false)]

/-- Pigeon `1` is not in hole `0`. -/
private def c₃ : CNFClause := [(pVar 1 0, false)]

/-- Pigeon `1` sits in hole `0`. -/
private def c₄ : CNFClause := [(pVar 1 0, true)]

/-- A refutation of the formula for two pigeons and one hole. -/
private def refutation : List CNFClause := [c₁, c₂, c₃, [(pVar 1 0, true)], []]

/-- The pigeonhole formula for two pigeons and one hole has exactly these four clauses. -/
example : formula 1 = [c₁, c₄, c₂, [(pVar 1 0, false), (pVar 0 0, false)]] := by
  decide

/-- The five lines form a resolution refutation. -/
private theorem refutation_valid : CNF.DAGDerivation (formula 1) refutation := by
  have h : CNF.DAGDerivation (formula 1) ([] ++ [c₁] ++ [c₂] ++ [c₃] ++ [c₄] ++ [[]]) := by
    refine .snoc (.snoc (.snoc (.snoc (.snoc .nil ?_) ?_) ?_) ?_) ?_
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inr ⟨pVar 0 0, c₁, c₂, by simp, by simp, by decide, by decide, by decide⟩
    · exact Or.inl (by decide)
    · exact Or.inr ⟨pVar 1 0, c₄, c₃, by simp, by simp, by decide, by decide, by decide⟩
  simpa [refutation, c₄] using h

/-- Haken's bound applied to the explicit refutation for two pigeons and one hole. -/
example : ∃ c : ℝ, 0 < c ∧ (2 : ℝ) ^ c ≤ 5 := by
  obtain ⟨c, hc, hbound⟩ := exists_exponential_resolution_lower_bound
  refine ⟨c, hc, ?_⟩
  have := hbound 1 le_rfl refutation refutation_valid (by decide)
  simpa [refutation] using this

/-- Refutations of the pigeonhole formulas cannot have bounded length: for every `N` some
pigeonhole formula needs more than `N` clauses in every refutation. -/
theorem refutation_length_unbounded (N : ℕ) :
    ∃ n, 1 ≤ n ∧ ∀ clauses : List CNFClause, CNF.DAGDerivation (formula n) clauses →
      clauses.getLast? = some [] → N < clauses.length := by
  obtain ⟨c, hc, hbound⟩ := exists_exponential_resolution_lower_bound
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt ((N : ℝ) / (c * Real.log 2))
  refine ⟨n + 1, by omega, fun clauses hd hl => ?_⟩
  have h := hbound (n + 1) (by omega) clauses hd hl
  have hexp : 1 + c * ((n + 1 : ℕ) : ℝ) * Real.log 2 ≤ (2 : ℝ) ^ (c * ((n + 1 : ℕ) : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 2)]
    linarith [Real.add_one_le_exp (c * ((n + 1 : ℕ) : ℝ) * Real.log 2)]
  have hcn : (N : ℝ) < c * ((n + 1 : ℕ) : ℝ) * Real.log 2 := by
    rw [div_lt_iff₀ (by positivity)] at hn
    push_cast
    nlinarith
  have hfin : (N : ℝ) < clauses.length := by linarith
  exact_mod_cast hfin

end CSLibExtTest.Logic.HakenPigeonhole
