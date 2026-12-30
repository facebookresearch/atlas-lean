/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.RankedGeneTreeUnrankedUnitCost
import Mathlib.Tactic.FinCases

/-! # Checks for unranked gene tree probabilities on the real RAM -/

@[expose] public section

namespace DomainsTest.Biology.PopulationGenetics.RankedGeneTreeUnrankedUnitCost

open Cslib.Computability
open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open Domains.Biology.PopulationGenetics.RankedGeneTree
open Finset

private def pair {n : ℕ} (a b : Fin n) (h : a ≠ b) : LineagePair n := ⟨{a, b}, card_pair h⟩

private def ab : RankedHistory 3
  | ⟨0, _⟩ => pair (n := 3) 0 1 (by decide)
  | ⟨1, _⟩ => pair (n := 2) 0 1 (by decide)

private noncomputable def dated (t : ℝ) (ht : 0 < t) : DatedTree 3 where
  history := ab
  age i := if i.val = 0 then 1 else 1 + t
  increasing := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all
  nonneg := by intro i; split <;> linarith

/-- For three species with the inner branch length `t > 0`, one program computes the probability
`1 - (2/3) exp (-t)` of the matching gene tree from the two divergence ages, within a number of
instructions that does not depend on `t`. -/
private theorem exists_run_triple : ∃ (code : List RealExpRAM.Instruction) (T : ℕ),
    ∀ (t : ℝ) (ht : 0 < t), ∃ mem, RealExpRAM.run code T 0 (Cost.input (dated t ht) ab) = some mem ∧
      mem 0 = 1 - 2 / 3 * Real.exp (-t) := by
  obtain ⟨code, C, h⟩ := unranked_unit_cost
  refine ⟨code, C * (rankings 3 (topology ab)).card * 3 ^ 5, fun t ht => ?_⟩
  obtain ⟨mem, h1, h2⟩ := h 3 (by decide) (dated t ht) ab
  refine ⟨mem, h1, h2.trans ?_⟩
  have hS : (dated t ht).toSpeciesTree (by decide) = triple t := by
    change SpeciesTree.node (.node (.leaf 0) (.leaf 1) ((1 + t) - 1)) (.leaf 2) 0 = _
    simp [triple]
  rw [hS, ← geneTreeProb_triple_matching, show topology ab = tripleTree {0, 1} by decide +kernel]

/-- When all clades of the gene tree are nested the topology has one ranking, and the budget is
`C n ^ 5`. -/
example : ∃ (code : List RealExpRAM.Instruction) (C : ℕ), ∀ (n : ℕ) (hn : 2 ≤ n) (S : DatedTree n)
    (G : RankedHistory n), (rankings n (topology G)).card = 1 → ∃ mem,
      RealExpRAM.run code (C * n ^ 5) 0 (Cost.input S G) = some mem ∧
        mem 0 = geneTreeProb (S.toSpeciesTree (by omega)) (· = topology G) := by
  obtain ⟨code, C, h⟩ := unranked_unit_cost
  refine ⟨code, C, fun n hn S G hR => ?_⟩
  simpa only [hR, mul_one] using h n hn S G

end DomainsTest.Biology.PopulationGenetics.RankedGeneTreeUnrankedUnitCost
