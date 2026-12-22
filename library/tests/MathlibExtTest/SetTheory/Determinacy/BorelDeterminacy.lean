/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.SetTheory.Determinacy.BorelDeterminacy

namespace MathlibExtTest.SetTheory.Determinacy.BorelDeterminacy

open MeasureTheory Set MathlibExt.SetTheory.Determinacy MathlibExt.SetTheory.DeterminacyWanted

private local instance setNatTopology : TopologicalSpace (Set ℕ) := ⊥
private local instance setNatDiscrete : DiscreteTopology (Set ℕ) := ⟨rfl⟩

-- Eventual emptiness is a countable union of closed tail conditions on an uncountable alphabet.
private def eventuallyEmpty : Set (ℕ → Set ℕ) :=
  ⋃ N : ℕ, ⋂ k : ℕ, {x | x (N + k) = ∅}

private theorem measurable_eventuallyEmpty : MeasurableSet[borel (ℕ → Set ℕ)] eventuallyEmpty := by
  apply MeasurableSet.iUnion
  intro N
  apply MeasurableSet.iInter
  intro k
  apply MeasurableSpace.measurableSet_generateFrom
  change IsOpen ((fun x : ℕ → Set ℕ => x (N + k)) ⁻¹' ({∅} : Set (Set ℕ)))
  exact (isOpen_discrete _).preimage (continuous_apply (N + k))

example : Determined eventuallyEmpty := determined_of_measurableSet_borel measurable_eventuallyEmpty

-- The complement exercises countable intersection of open conditions, with the same move space.
example : ¬ IWins eventuallyEmptyᶜ → IIWins eventuallyEmptyᶜ :=
  (determined_of_measurableSet_borel measurable_eventuallyEmpty.compl).resolve_left

end MathlibExtTest.SetTheory.Determinacy.BorelDeterminacy
