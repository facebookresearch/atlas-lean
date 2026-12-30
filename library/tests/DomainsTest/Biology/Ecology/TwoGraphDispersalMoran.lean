/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.TwoGraphDispersalMoran
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Tests for the Moran process on two dispersal graphs

* On two sites joined by an edge, in the neutral case, a single mutant takes over in one step with
  probability `1/2` and is lost with probability `1/2`.
* On three sites, with mutant offspring moving along the path `0 - 1 - 2` and resident offspring
  along the triangle, a single mutant at `0` reaches `{0, 1}` in one step with probability `1/3`,
  never reaches `{0, 2}` in one step, and is lost with probability `1/3`.
* On a single site the mutant has already taken over: `ρ = 1`.
-/

open Finset SimpleGraph Filter
open Domains.Biology.Ecology.TwoGraphDispersalMoran
open Domains.Biology.Ecology.BirthDeathMoran (dispersal fitness)
open Domains.Biology.Ecology.DeathBirthMoran (replace)
open Domains.Biology.Ecology.BdDbMoran (replacementMatrix fixationProbFrom)

/-- Two sites, neutral case: the single mutant at `0` takes over in one step with probability
`1/2`. -/
example : transitionMatrix (⊤ : SimpleGraph (Fin 2)) ⊤ connected_top connected_top 1 1 {0} univ =
    1 / 2 := by
  have h₁ : ({1, 0} : Finset (Fin 2)) = univ := by decide
  have h₂ : (∅ : Finset (Fin 2)) ≠ univ := by decide
  simp [transitionMatrix, replacementMatrix, Fin.sum_univ_two, fitness, dispersal, replace, h₁, h₂]

/-- Two sites, neutral case: the single mutant at `0` is lost in one step with probability `1/2`. -/
example : transitionMatrix (⊤ : SimpleGraph (Fin 2)) ⊤ connected_top connected_top 1 1 {0} ∅ =
    1 / 2 := by
  have h₁ : ({1, 0} : Finset (Fin 2)) ≠ ∅ := by decide
  simp [transitionMatrix, replacementMatrix, Fin.sum_univ_two, fitness, dispersal, replace, h₁]

/-- Mutant offspring along the path `0 - 1 - 2`, resident offspring along the triangle: the single
mutant at `0` reaches `{0, 1}` in one step with probability `1/3`. -/
example : transitionMatrix (pathGraph 3) ⊤ (connected_pathGraph.mpr (by norm_num)) connected_top
    1 1 {0} {0, 1} = 1 / 3 := by
  have hd : (pathGraph 3).degree 0 = 1 := by decide
  have h₁ : (pathGraph 3).Adj 0 1 := by decide
  have h₂ : ¬(pathGraph 3).Adj 0 2 := by decide
  have h₃ : ({1, 0} : Finset (Fin 3)) = {0, 1} := by decide
  have h₄ : (∅ : Finset (Fin 3)) ≠ {0, 1} := by decide
  have h₅ : ({0} : Finset (Fin 3)) ≠ {0, 1} := by decide
  simp [transitionMatrix, replacementMatrix, Fin.sum_univ_three, fitness, dispersal, replace, hd,
    h₁, h₂, h₃, h₄, h₅]

/-- Mutant offspring along the path `0 - 1 - 2`: the single mutant at `0` cannot place an offspring
on `2`, which is not its neighbour on the path. -/
example : transitionMatrix (pathGraph 3) ⊤ (connected_pathGraph.mpr (by norm_num)) connected_top
    1 1 {0} {0, 2} = 0 := by
  have hd : (pathGraph 3).degree 0 = 1 := by decide
  have h₁ : (pathGraph 3).Adj 0 1 := by decide
  have h₂ : ¬(pathGraph 3).Adj 0 2 := by decide
  have h₃ : ({1, 0} : Finset (Fin 3)) ≠ {0, 2} := by decide
  have h₄ : (∅ : Finset (Fin 3)) ≠ {0, 2} := by decide
  have h₅ : ({0} : Finset (Fin 3)) ≠ {0, 2} := by decide
  simp [transitionMatrix, replacementMatrix, Fin.sum_univ_three, fitness, dispersal, replace, hd,
    h₁, h₂, h₃, h₄, h₅]

/-- Resident offspring along the triangle: the single mutant at `0` is lost in one step with
probability `1/3`. -/
example : transitionMatrix (pathGraph 3) ⊤ (connected_pathGraph.mpr (by norm_num)) connected_top
    1 1 {0} ∅ = 1 / 3 := by
  have hd : (pathGraph 3).degree 0 = 1 := by decide
  have h₁ : (pathGraph 3).Adj 0 1 := by decide
  have h₂ : ¬(pathGraph 3).Adj 0 2 := by decide
  have h₃ : ({1, 0} : Finset (Fin 3)) ≠ ∅ := by decide
  have h₅ : ({0} : Finset (Fin 3)) ≠ ∅ := by decide
  simp [transitionMatrix, replacementMatrix, Fin.sum_univ_three, fitness, dispersal, replace, hd,
    h₁, h₂, h₃, h₅]
  norm_num

/-- On a single site the mutant has already taken over: `ρ = 1`. -/
example : fixationProb (⊤ : SimpleGraph Unit) ⊤ connected_top connected_top 1 = 1 := by
  have hS : ∀ S : Finset Unit, S = ∅ ∨ S = univ := by
    intro S
    rcases S.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · exact Or.inl h
    · exact Or.inr (eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx)
  have hP : transitionMatrix (⊤ : SimpleGraph Unit) ⊤ connected_top connected_top 1 1 = 1 := by
    ext S T
    rcases hS S with rfl | rfl <;> rcases hS T with rfl | rfl <;>
      simp [transitionMatrix, replacementMatrix, fitness, dispersal, replace]
  have hlim : fixationProbFrom (transitionMatrix (⊤ : SimpleGraph Unit) ⊤ connected_top
      connected_top 1 1) {()} = 1 := by
    rw [hP, fixationProbFrom]
    have h : ({()} : Finset Unit) = univ := by decide
    simp only [one_pow, h, Matrix.one_apply_eq]
    exact tendsto_const_nhds.limUnder_eq
  simp [fixationProb, hlim]
