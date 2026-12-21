/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.ProductIndependentRegulatoryModules
import Mathlib.Tactic.NormNum

/-!
# Tests for independent regulatory modules

Two communicating states exercise uniqueness and coordinatewise factorization.
Two disjoint communicating pairs exercise the nonfactorizing-mixture conclusion.
-/

namespace DomainsTest.Biology.Dynamics.ProductIndependentRegulatoryModules

open Matrix
open WantedExt.Biology.LaplacianDynamicsMatrixTreeWanted
open WantedExt.Biology.ProductIndependentRegulatoryModulesWanted
open MathlibExt.Biology.Dynamics.SystemsBiology

private def twoStateRates (i j : Bool) : ℝ := if i = j then 0 else 1

private theorem twoState_diag (i : Bool) : twoStateRates i i = 0 := by
  simp [twoStateRates]

private theorem twoState_nonneg (i j : Bool) : 0 ≤ twoStateRates i j := by
  unfold twoStateRates
  split_ifs <;> norm_num

private theorem twoState_irreducible : IsIrreducible (rateMatrix twoStateRates) := by
  intro i j
  by_cases hij : i = j
  · subst j
    exact .refl
  · exact .single ⟨hij, by simp [rateMatrix, twoStateRates, hij]⟩

example : ∃! u : Bool × Bool → ℝ,
    IsSteadyProbability (independentRates twoStateRates twoStateRates) u := by
  exact ((product_theorem_independent_regulatory_modules twoStateRates twoStateRates
    twoState_diag twoState_diag twoState_nonneg twoState_nonneg).2.2.1
    twoState_irreducible twoState_irreducible).2.2.2.2.1

example (u : Bool × Bool → ℝ)
    (hu : IsSteadyProbability (independentRates twoStateRates twoStateRates) u) :
    ∀ i j, u (i, j) = 1 / 4 := by
  let a : Bool → ℝ := fun _ => 1 / 2
  have ha : IsSteadyProbability twoStateRates a := by
    refine ⟨fun _ => by norm_num [a], ?_, ?_⟩
    · norm_num [a, Fintype.sum_bool]
    · funext i
      cases i <;> norm_num [laplacian, Matrix.mulVec, dotProduct, twoStateRates,
        a, Fintype.sum_bool]
  have h := ((product_theorem_independent_regulatory_modules twoStateRates twoStateRates
    twoState_diag twoState_diag twoState_nonneg twoState_nonneg).2.2.1
    twoState_irreducible twoState_irreducible).2.2.2.2.2 a a u ha ha hu
  intro i j
  have hij := h i j
  norm_num [a] at hij
  exact hij

private def blocksRates (p q : Bool × Bool) : ℝ :=
  if p.1 = q.1 ∧ p.2 ≠ q.2 then 1 else 0

private theorem blocks_diag (p : Bool × Bool) : blocksRates p p = 0 := by
  simp [blocksRates]

private theorem blocks_nonneg (p q : Bool × Bool) : 0 ≤ blocksRates p q := by
  unfold blocksRates
  split_ifs <;> norm_num

private theorem blocks_reaches (p q : Bool × Bool) (hpq : p.1 = q.1) :
    Relation.ReflTransGen (fun a b => 0 < blocksRates a b) p q := by
  by_cases he : p = q
  · subst q
    exact .refl
  · have hne : p.2 ≠ q.2 := fun h => he (Prod.ext hpq h)
    exact .single (by simp [blocksRates, hpq, hne])

private theorem blocks_terminal (c : Bool) : IsTerminal blocksRates {p | p.1 = c} := by
  refine ⟨⟨⟨(c, false), rfl⟩, ?_, ?_⟩, ?_⟩
  · intro p hp q hq
    exact ⟨blocks_reaches p q (hp.trans hq.symm),
      blocks_reaches q p (hq.trans hp.symm)⟩
  · intro p hp q hpq
    have h := hpq.1
    clear hpq
    induction h with
    | refl => exact hp
    | @tail b d _ hbd ih =>
      have he : b.1 = d.1 := by
        by_contra he
        simp [blocksRates, he] at hbd
      exact he.symm.trans ih
  · intro p hp q hpq
    have he : p.1 = q.1 := by
      by_contra he
      simp [blocksRates, he] at hpq
    exact he.symm.trans hp

example : ∃ u : (Bool × Bool) × (Bool × Bool) → ℝ,
    IsSteadyProbability (independentRates blocksRates blocksRates) u ∧
      ¬ ∃ (a b : Bool × Bool → ℝ), ∀ i j, u (i, j) = a i * b j := by
  have hne : ({p : Bool × Bool | p.1 = false} : Set (Bool × Bool)) ≠
      {p : Bool × Bool | p.1 = true} := by
    intro he
    have h : (false, false) ∈ ({p : Bool × Bool | p.1 = true} : Set (Bool × Bool)) :=
      he ▸ (show (false, false) ∈ ({p : Bool × Bool | p.1 = false} : Set (Bool × Bool))
        from rfl)
    simp at h
  have ht : ∃ C₁ C₂ : Set (Bool × Bool),
      IsTerminal blocksRates C₁ ∧ IsTerminal blocksRates C₂ ∧ C₁ ≠ C₂ :=
    ⟨_, _, blocks_terminal false, blocks_terminal true, hne⟩
  exact (product_theorem_independent_regulatory_modules blocksRates blocksRates
    blocks_diag blocks_diag blocks_nonneg blocks_nonneg).2.2.2 ht ht

end DomainsTest.Biology.Dynamics.ProductIndependentRegulatoryModules
