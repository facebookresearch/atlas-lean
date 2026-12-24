/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Probabilistic.PositivePCTL
import Mathlib.Probability.ProbabilityMassFunction.Constructions

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Cslib.Probabilistic.PositivePCTL

private noncomputable def chain : DTMC Bool Bool where
  initial := false
  transition _ := PMF.pure true
  label s := {s}

private theorem finiteSupport (s : Bool) : (chain.transition s).support.Finite :=
  Set.toFinite _

private def run : chain.InfinitePath false where
  states n := n != 0
  starts := rfl
  step_pos n := by simp [chain, PMF.pure_apply]

-- The next state is true even though the starting state is false.
example : PathFormula.satisfies chain finiteSupport (.next (.atom true)) run := by
  change true ∈ ({true} : Set Bool)
  exact Set.mem_singleton _

example : ¬ PathFormula.satisfies chain finiteSupport (.next (.atom false)) run := by
  change false ∉ ({true} : Set Bool)
  simp

-- Until can hit at time zero without its left operand holding there.
example : PathFormula.satisfies chain finiteSupport (.until (.atom true) (.atom false)) run := by
  exact ⟨0, Set.mem_singleton _, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩

private def tautology : StateFormula Bool := .disj (.atom true) (.negAtom true)
private def contradiction : StateFormula Bool := .conj (.atom true) (.negAtom true)

-- The guard holds forever and the target never holds: only weak until succeeds.
example : PathFormula.satisfies chain finiteSupport (.weakUntil tautology contradiction) run := by
  exact Or.inr fun i ↦ em (true ∈ chain.label (run.states i))

example : ¬ PathFormula.satisfies chain finiteSupport (.until tautology contradiction) run := by
  rintro ⟨_, ⟨h, hn⟩, _⟩
  exact hn h

private theorem measure_next_tautology (s : Bool) :
    chain.pathMeasure s {π | PathFormula.satisfies chain finiteSupport (.next tautology) π} =
      1 := by
  have h : {π | PathFormula.satisfies chain finiteSupport (.next tautology) π} =
      (univ : Set (chain.InfinitePath s)) := by
    exact Set.eq_univ_of_forall fun π ↦ em (true ∈ chain.label (π.states 1))
  rw [h, measure_univ]

-- At equality, the non-strict bound accepts and the strict bound rejects.
private def one : Set.Iic (1 : ℝ≥0∞) := ⟨1, Set.mem_Iic.mpr le_rfl⟩

example : StateFormula.satisfies chain finiteSupport (.prob (.ge one) (.next tautology)) false := by
  change 1 ≤ chain.pathMeasure false
    {π | PathFormula.satisfies chain finiteSupport (.next tautology) π}
  rw [measure_next_tautology]

example : ¬ StateFormula.satisfies chain finiteSupport (.prob (.gt one) (.next tautology))
    false := by
  change ¬ 1 < chain.pathMeasure false
    {π | PathFormula.satisfies chain finiteSupport (.next tautology) π}
  rw [measure_next_tautology]
  exact lt_irrefl _

end Cslib.Probabilistic.PositivePCTL
