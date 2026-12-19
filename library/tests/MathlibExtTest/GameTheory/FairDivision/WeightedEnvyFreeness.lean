/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.FairDivision.WeightedEnvyFreeness
import Mathlib.Tactic.NormNum.Basic

/-!
# Tests for weighted envy-freeness

Two agents with unit weights value each of two goods at `1`. Giving each agent one good is
weighted envy-free with no adjustment. Giving both goods to agent `0` is not weighted envy-free
with `x = 1` and `y = 0`: removing one good from agent `0`'s bundle still leaves agent `1`
envious. It is weighted envy-free with `x = y = 1`, where the removed good is also credited to
agent `1`.
-/

set_option autoImplicit false

namespace MathlibExtTest.GameTheory.FairDivision.WeightedEnvyFreeness

open MathlibExt.GameTheory.FairDivision.Indivisible

private def unitWeights (_ : Fin 2) : ℝ := 1

private def unitValues (_ : Fin 2) (_ : Fin 2) : ℝ := 1

/-- Good `g` goes to agent `g`. -/
private def split (g : Fin 2) : Fin 2 := g

/-- Both goods go to agent `0`. -/
private def toZero (_ : Fin 2) : Fin 2 := 0

private theorem bundle_split_zero : bundle split 0 = {0} := by decide

private theorem bundle_split_one : bundle split 1 = {1} := by decide

private theorem bundle_toZero_zero : bundle toZero 0 = Finset.univ := by decide

private theorem bundle_toZero_one : bundle toZero 1 = ∅ := by decide

/-- One good each needs no adjustment bundle. -/
example : IsWeightedEnvyFree unitWeights 0 0 unitValues split := by
  simp only [isWeightedEnvyFree_iff, Fin.forall_fin_two]
  refine ⟨⟨⟨∅, ?_⟩, ⟨∅, ?_⟩⟩, ⟨∅, ?_⟩, ⟨∅, ?_⟩⟩ <;>
    norm_num [bundleValue, bundle_split_zero, bundle_split_one, unitValues, unitWeights]

/-- Removing at most one good from a two-good bundle leaves the empty-handed agent envious. -/
example : ¬ IsWeightedEnvyFree unitWeights 1 0 unitValues toZero := by
  intro h
  obtain ⟨B, -, hcard, hineq⟩ := h 1 0
  rw [bundle_toZero_zero, bundle_toZero_one] at hineq
  norm_num [bundleValue, unitValues, unitWeights] at hineq
  omega

/-- Crediting the removed good to the empty-handed agent restores weighted envy-freeness. -/
example : IsWeightedEnvyFree unitWeights 1 1 unitValues toZero := by
  simp only [isWeightedEnvyFree_iff, Fin.forall_fin_two]
  refine ⟨⟨⟨∅, ?_⟩, ⟨∅, ?_⟩⟩, ⟨{0}, ?_⟩, ⟨∅, ?_⟩⟩ <;>
    norm_num [bundleValue, bundle_toZero_zero, bundle_toZero_one, unitValues, unitWeights]

end MathlibExtTest.GameTheory.FairDivision.WeightedEnvyFreeness
