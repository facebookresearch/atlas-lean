/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.CutAndChoose

/-!
# Tests for proportionality and envy-freeness with two agents

The cake is `Bool`, with two atoms. Agent `0` values only `true`, a point mass that no
Robertson–Webb valuation allows; agent `1` values each atom at `1/2`.
* Giving `true` to agent `0` and `false` to agent `1` is proportional, hence envy-free.
* The swapped allocation leaves agent `0` a piece worth `0`, so it is not proportional, hence not
  envy-free.
* The allocation of two empty pieces is envy-free but not proportional.
-/

namespace MathlibExtTest.GameTheory.FairDivision.ProportionalEnvyFreeTwoAgents

open MathlibExt.GameTheory.FairDivision

-- Agent `0` values a piece by whether it contains `true`; agent `1` by half its number of atoms.
noncomputable def val (i : Fin 2) (X : Set Bool) : ℝ :=
  open Classical in
  if i = 0 then (if true ∈ X then 1 else 0)
  else ((if true ∈ X then 1 else 0) + (if false ∈ X then 1 else 0)) / 2

-- Agent `0` gets `true` and agent `1` gets `false`.
def alloc : Fin 2 → Set Bool := ![{true}, {false}]

-- The swapped allocation.
def swapped : Fin 2 → Set Bool := ![{false}, {true}]

-- Each agent values the two pieces of `alloc` at `1` in total.
theorem complete_alloc : ∀ i, val i (alloc 0) + val i (alloc 1) = 1 := by
  intro i
  fin_cases i <;> norm_num [val, alloc]

-- Each agent values the two pieces of `swapped` at `1` in total.
theorem complete_swapped : ∀ i, val i (swapped 0) + val i (swapped 1) = 1 := by
  intro i
  fin_cases i <;> norm_num [val, swapped]

example : ∀ i j, val i (alloc j) ≤ val i (alloc i) := by
  refine (proportional_iff_envyFree_of_fin_two val alloc complete_alloc).mp ?_
  intro i
  fin_cases i <;> norm_num [val, alloc]

example : ¬ ∀ i j, val i (swapped j) ≤ val i (swapped i) := by
  rw [← proportional_iff_envyFree_of_fin_two val swapped complete_swapped]
  intro h
  have h0 := h 0
  norm_num [val, swapped] at h0

-- Two empty pieces.
def empty : Fin 2 → Set Bool := fun _ => ∅

example : (∀ i j, val i (empty j) ≤ val i (empty i)) ∧ ¬ ∀ i, 1 / 2 ≤ val i (empty i) :=
  envyFree_and_not_proportional_of_eq_empty val (fun i => by fin_cases i <;> simp [val]) empty
    (fun _ => rfl)

end MathlibExtTest.GameTheory.FairDivision.ProportionalEnvyFreeTwoAgents
