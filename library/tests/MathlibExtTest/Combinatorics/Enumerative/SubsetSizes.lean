/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SubsetSizes
import Mathlib.Data.Set.Finite.Basic

/-! # Finite subsets of an infinite class with a size-zero object -/

open MetaMathlibExt

namespace SubsetSizes

private def naturals : CombinatorialClass where
  Obj := ℕ
  countable_obj := inferInstance
  size := id
  finite_layer n := Set.finite_singleton n

example (n : ℕ) : Finite {s : Finset ℕ // (subsets naturals).size s = n} :=
  (subsets naturals).finite_layer n

-- The empty set and the nonempty singleton {0} both belong to the zero layer.
example : (subsets naturals).size (∅ : Finset ℕ) = 0 ∧
    ∃ s : Finset ℕ, s ≠ ∅ ∧ (subsets naturals).size s = 0 := by
  obtain ⟨_, empty, zero⟩ := rules naturals
  refine ⟨empty, {0}, Finset.singleton_ne_empty _, (zero _).mpr ?_⟩
  change ∀ x ∈ ({0} : Finset ℕ), x = 0
  simp

-- Repeating an entry does not increase the size of a finite subset.
example : (subsets naturals).size ({2, 2, 1} : Finset ℕ) = 3 := by
  change ∑ x ∈ ({2, 2, 1} : Finset ℕ), x = 3
  simp

end SubsetSizes
