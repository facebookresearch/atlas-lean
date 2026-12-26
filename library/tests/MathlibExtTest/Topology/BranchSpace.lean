/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.BinaryBranchSpace
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic

open BranchSpace Set Topology TopologicalSpace

namespace BranchSpaceTest

-- A single uncountable branch is compact, but its isolated core prevents separability.
example : let A := fun _ : Unit ↦ (univ : Set ℝ)
    let _ := topology A
    IsCompact (univ : Set (ℝ ⊕ Unit)) ∧ ¬SeparableSpace (ℝ ⊕ Unit) := by
  let A := fun _ : Unit ↦ (univ : Set ℝ)
  let := topology A
  constructor
  · apply (compact_iff A univ).mpr; constructor
    · exact Set.toFinite _
    · apply finite_empty.subset; rintro d ⟨_, hn⟩
      exact (hn (mem_iUnion₂.mpr ⟨default, trivial, trivial⟩)).elim
  · intro hs
    have : SeparableSpace ↥(univ : Set (ℝ ⊕ Unit)) := (Homeomorph.Set.univ _).isOpenEmbedding.separableSpace
    have hc := ((separable_iff A univ).mp this).1
    exact not_countable (α := ℝ) (countable_univ_iff.mp (by simpa using hc))

-- Deleting just its label leaves an uncountable discrete core, hence not Lindelöf.
example : let A := fun _ : Unit ↦ (univ : Set ℝ)
    let _ := topology A
    ¬IsLindelof (range (Sum.inl : ℝ → ℝ ⊕ Unit)) := by
  let A := fun _ : Unit ↦ (univ : Set ℝ)
  let := topology A
  change ¬ IsLindelof (range (Sum.inl : ℝ → ℝ ⊕ Unit))
  intro h
  have hc := ((lindelof_iff A _).mp h).2
  exact not_countable (α := ℝ) (countable_univ_iff.mp (by simpa using hc))

-- A countably infinite collection of pure labels is separable and Lindelöf but not compact.
example (A : ℕ → Set ℕ) : let _ := topology A
    let S := range (Sum.inr : ℕ → ℕ ⊕ ℕ)
    SeparableSpace S ∧ IsLindelof S ∧ ¬IsCompact S := by
  let := topology A
  let S := range (Sum.inr : ℕ → ℕ ⊕ ℕ)
  change SeparableSpace S ∧ IsLindelof S ∧ ¬IsCompact S
  refine ⟨(separable_iff A S).mpr ⟨to_countable _, to_countable _⟩,
    (lindelof_iff A S).mpr ⟨to_countable _, to_countable _⟩, ?_⟩
  intro h; have hf := ((compact_iff A S).mp h).1
  exact infinite_univ (by simpa [S] using hf)

-- Infinite overlap destroys Hausdorff separation, not the covering criteria.
example : let A := fun _ : Bool ↦ (univ : Set ℕ)
    let _ := topology A
    IsCompact (univ : Set (ℕ ⊕ Bool)) ∧ ¬T2Space (ℕ ⊕ Bool) := by
  let A := fun _ : Bool ↦ (univ : Set ℕ)
  let := topology A
  constructor
  · apply (compact_iff A univ).mpr; constructor
    · exact Set.toFinite _
    · apply finite_empty.subset; rintro d ⟨_, hn⟩
      exact (hn (mem_iUnion₂.mpr ⟨default, trivial, trivial⟩)).elim
  · intro h; have hf := (hausdorff_iff A).1.mp h (show false ≠ true by decide)
    exact infinite_univ (by simpa [A] using hf)

end BranchSpaceTest
