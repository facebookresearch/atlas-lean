/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.TradingCycleStrategyproof
import Mathlib.Tactic.FinCases

namespace MathlibExt.GameTheory.Matching.HousingMarket
open Function MathlibExt.Order

/-! ## Worked problem and a counterexample to a stronger assertion

The market is `threeAgentMarket`: agent `i` owns house `i`, with best-first rankings `1,0,2`,
`0,2,1` and `0,1,2`. In round `0` the arrows are `0 → 1`, `1 → 0`, `2 → 0`, so agents `0` and
`1` swap and agent `2` is left with its own house, its worst one. -/

namespace ThreeAgent

open StableMechanism (rankOrder rank3)

theorem topOwner_univ : threeAgentMarket.topOwner Set.univ = ![1, 0, 0] := by
  funext i
  fin_cases i
  · exact threeAgentMarket.topOwner_eq 0 (Set.mem_univ 1) (by decide)
  · exact threeAgentMarket.topOwner_eq 1 (Set.mem_univ 0) (by decide)
  · exact threeAgentMarket.topOwner_eq 2 (Set.mem_univ 0) (by decide)

theorem ttcRemaining_zero : threeAgentMarket.ttcRemaining 0 = Set.univ := rfl

theorem mem_cycle (x : Fin 3) (hx : x = 0 ∨ x = 1) :
    x ∈ threeAgentMarket.topCycleAgents (threeAgentMarket.ttcRemaining 0) := by
  rw [ttcRemaining_zero]
  refine (threeAgentMarket.mem_topCycleAgents_iff').mpr ⟨Set.mem_univ x, ?_⟩
  refine mem_periodicPts.mpr ⟨2, by decide, ?_⟩
  show (threeAgentMarket.topOwner Set.univ)^[2] x = x
  rw [iterate_succ_apply', iterate_one, topOwner_univ]
  rcases hx with rfl | rfl <;> rfl

theorem ttcTrade_of_cycle (x : Fin 3) (hx : x = 0 ∨ x = 1) :
    threeAgentMarket.ttcTrade x = ![1, 0, 0] x := by
  rw [threeAgentMarket.ttcTrade_eq_of_mem_topCycleAgents (mem_cycle x hx), ttcRemaining_zero,
    topOwner_univ]

/-- Truthful TTC allocation of the three-agent market: `(1, 0, 2)`. -/
public theorem ttcAllocation_values : threeAgentMarket.ttcAllocation 0 = 1 ∧
    threeAgentMarket.ttcAllocation 1 = 0 ∧ threeAgentMarket.ttcAllocation 2 = 2 := by
  have h0 : threeAgentMarket.ttcAllocation 0 = 1 := by
    rw [ttcAllocation_apply]
    show threeAgentMarket.endowment (threeAgentMarket.ttcTrade 0) = 1
    rw [ttcTrade_of_cycle 0 (Or.inl rfl)]
    rfl
  have h1 : threeAgentMarket.ttcAllocation 1 = 0 := by
    rw [ttcAllocation_apply]
    show threeAgentMarket.endowment (threeAgentMarket.ttcTrade 1) = 0
    rw [ttcTrade_of_cycle 1 (Or.inr rfl)]
    rfl
  have n0 : threeAgentMarket.ttcAllocation 2 ≠ 1 := fun h =>
    absurd (threeAgentMarket.ttcAllocation.injective (h.trans h0.symm)) (by decide)
  have n1 : threeAgentMarket.ttcAllocation 2 ≠ 0 := fun h =>
    absurd (threeAgentMarket.ttcAllocation.injective (h.trans h1.symm)) (by decide)
  refine ⟨h0, h1, ?_⟩
  revert n0 n1
  generalize threeAgentMarket.ttcAllocation 2 = a
  revert a
  decide

/-- **Worked problem.** Agent `2` receives its worst house under truth, yet no report helps it:
for every market that changes only agent `2`'s preferences, agent `2` still receives house `2`. -/
theorem agent2_any_report (N : HousingMarket (Fin 3) (Fin 3))
    (hE : N.endowment = threeAgentMarket.endowment)
    (hP : ∀ x, x ≠ 2 → N.pref x = threeAgentMarket.pref x) :
    N.ttcAllocation 2 = 2 := by
  have hsp := ttcAllocation_strategyproof threeAgentMarket N 2 hE hP
  rw [ttcAllocation_values.2.2] at hsp
  revert hsp
  generalize N.ttcAllocation 2 = h
  revert h
  decide

/-- Agent `0` reports its own house first: `0,1,2`. -/
abbrev ownFirst : StrictTotalOrder (Fin 3) := rankOrder (rank3 0 1) (by decide)

/-- The three-agent market after agent `0` reports `ownFirst`. -/
def misreportMarket : HousingMarket (Fin 3) (Fin 3) where
  endowment := Equiv.refl _
  pref := Function.update threeAgentMarket.pref 0 ownFirst

theorem misreportMarket_pref_ne (x : Fin 3) (hx : x ≠ 0) :
    misreportMarket.pref x = threeAgentMarket.pref x := by
  exact Function.update_of_ne hx _ _

/-- After the misreport agent `0` keeps its own house (individual rationality for the report). -/
theorem misreport_ttcAllocation_zero : misreportMarket.ttcAllocation 0 = 0 := by
  have hir := misreportMarket.ttcAllocation_not_lt_endowment 0
  have hpref : misreportMarket.pref 0 = ownFirst := by
    rfl
  rw [hpref] at hir
  change ¬ ownFirst.lt 0 (misreportMarket.ttcAllocation 0) at hir
  revert hir
  generalize misreportMarket.ttcAllocation 0 = h
  revert h
  decide

/-- **Counterexample to a stronger assertion.** Strategy-proofness cannot be strengthened to
invariance of an agent's TTC house under its own report: agent `0` receives house `1` truthfully
and house `0` (strictly worse for it) after reporting its own house first. -/
theorem not_report_invariant :
    ¬ ∀ (N : HousingMarket (Fin 3) (Fin 3)) (i : Fin 3),
      N.endowment = threeAgentMarket.endowment →
      (∀ x, x ≠ i → N.pref x = threeAgentMarket.pref x) →
      N.ttcAllocation i = threeAgentMarket.ttcAllocation i := by
  intro h
  have := h misreportMarket 0 rfl misreportMarket_pref_ne
  rw [misreport_ttcAllocation_zero, ttcAllocation_values.1] at this
  exact absurd this (by decide)

/-- The misreport is strictly worse for agent `0` under its true preferences. -/
theorem misreport_strictly_worse :
    (threeAgentMarket.pref 0).lt (threeAgentMarket.ttcAllocation 0)
      (misreportMarket.ttcAllocation 0) := by
  rw [misreport_ttcAllocation_zero, ttcAllocation_values.1]
  decide

end ThreeAgent

/-- Dropping `g i ∈ R` from the periodic-orbit lemma can reverse its rank inequality. -/
example :
    let R : Set Bool := {false}
    let f : Bool → Bool := fun _ => false
    let g := Bool.not
    let ρ : Bool → ℕ := fun b => if b then 0 else 1
    (∀ y ∈ R, y ≠ false → g y = f y) ∧ (∀ y ∈ R, f y ∈ R) ∧
      (∀ y ∈ R, ρ (f y) ≤ ρ y) ∧ g (g false) = false ∧ g false ∉ R ∧
      ¬ ρ false ≤ ρ (g false) := by decide

#print axioms ThreeAgent.agent2_any_report
#print axioms ThreeAgent.misreport_strictly_worse
end MathlibExt.GameTheory.Matching.HousingMarket
