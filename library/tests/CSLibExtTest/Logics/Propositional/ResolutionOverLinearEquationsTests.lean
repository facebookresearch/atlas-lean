/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.ResolutionOverLinearEquations
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests for resolution over linear equations

On one variable `x₀`, the formula `x₀ ∧ ¬x₀` translates to the disjunctions `x₀ = 1` and
`x₀ = 0`. Subtracting the second from the first gives `0 = 1`, and simplification removes it,
leaving the empty disjunction: an R(lin) refutation of four lines and size `2 + 1 + 1 + 0 = 4`.
Soundness then shows the formula is unsatisfiable. The Boolean axiom `(x₀ = 0) ∨ (x₀ = 1)` holds
under both assignments, and the equation `x₀ = 2` under neither.
-/

open Cslib.Logic.LegacyPL Cslib.Logic.LegacyPL.RLin

namespace ResolutionOverLinearEquationsTests

/-- The formula `x₀ ∧ ¬x₀`. -/
def contradiction : CNF := [[(0, true)], [(0, false)]]

/-- The equation `x₀ = b`. -/
abbrev x₀ (b : ℤ) : LinEq 1 := LinEq.var 0 b

theorem translateClause_pos : translateClause 1 [(0, true)] = {x₀ 1} := by
  simp [translateClause, translateLiteral]

theorem translateClause_neg : translateClause 1 [(0, false)] = {x₀ 0} := by
  simp [translateClause, translateLiteral]

theorem sub_eq : x₀ 1 - x₀ 0 = LinEq.zeroEq 1 :=
  LinEq.ext (funext fun j => by simp [LinEq.var, LinEq.zeroEq]) (by simp [LinEq.var, LinEq.zeroEq])

/-- The refutation: `x₀ = 1`, `x₀ = 0`, `0 = 1`, and the empty disjunction. -/
def refutation : List (Disj 1) := [{x₀ 1}, {x₀ 0}, {LinEq.zeroEq 1}, ∅]

theorem refutation_isCNFRefutation : IsCNFRefutation contradiction refutation := by
  refine ⟨by simp [VarsBelow, contradiction], ?_, rfl⟩
  have h₁ : Step (translate 1 contradiction) [] {x₀ 1} :=
    .ax (by simp [translate, contradiction, translateClause_pos])
  have h₂ : Step (translate 1 contradiction) [{x₀ 1}] {x₀ 0} :=
    .ax (by simp [translate, contradiction, translateClause_neg])
  have h₃ : Step (translate 1 contradiction) [{x₀ 1}, {x₀ 0}] {LinEq.zeroEq 1} := by
    have := Step.resolveSub (K := translate 1 contradiction) (earlier := [{x₀ 1}, {x₀ 0}])
      (A := ∅) (B := ∅) (L₁ := x₀ 1) (L₂ := x₀ 0) (by simp) (by simp)
    simpa [sub_eq] using this
  have h₄ : Step (translate 1 contradiction) [{x₀ 1}, {x₀ 0}, {LinEq.zeroEq 1}] ∅ :=
    .simplify (k := 1) one_ne_zero (by simp)
  exact (((IsProof.nil.snoc h₁).snoc h₂).snoc h₃).snoc h₄

example : ¬ CNFSat contradiction := refutation_isCNFRefutation.not_cnfSat

example : proofSize refutation = 4 := by
  simp [proofSize, refutation, Disj.size, LinEq.size, LinEq.var, LinEq.zeroEq]

example (σ : Fin 1 → Bool) : (Disj.boolAxiom 0).Satisfied σ := Disj.satisfied_boolAxiom σ 0

example (σ : Fin 1 → Bool) : ¬ (x₀ 2).Holds σ := by
  rw [LinEq.holds_var_iff]
  cases σ 0 <;> simp

example : (∃ lines : List (Disj 1), IsCNFRefutation contradiction lines) :=
  ⟨refutation, refutation_isCNFRefutation⟩

end ResolutionOverLinearEquationsTests
