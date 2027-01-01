/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.LittlestoneUnion
import Mathlib.Tactic

/-! # The Littlestone dimension of a union and of a finite class: checks -/

open Cslib.MachineLearning.Littlestone Cslib.MachineLearning.PACLearning

namespace CSLibExtTest.MachineLearning.LittlestoneUnion

variable {X : Type*}

-- The empty class has Littlestone dimension zero.
private theorem littlestoneDimension_empty :
    littlestoneDimension (∅ : ConceptClass X Bool) = 0 := by
  have h := littlestoneDimension_le_log_ncard (Set.finite_empty : (∅ : ConceptClass X Bool).Finite)
  simpa using h

-- A single concept has Littlestone dimension zero.
private theorem littlestoneDimension_singleton (f : X → Bool) :
    littlestoneDimension ({f} : ConceptClass X Bool) = 0 := by
  have h := littlestoneDimension_le_log_ncard (Set.finite_singleton f)
  simpa using h

-- Adding one concept raises the dimension by at most one.
example (H : ConceptClass X Bool) (f : X → Bool) :
    littlestoneDimension (H ∪ {f}) ≤ littlestoneDimension H + 1 := by
  simpa [littlestoneDimension_singleton] using littlestoneDimension_union_le H {f}

-- With the empty class the bound reads `Ldim H ≤ Ldim H + 1`.
example (H : ConceptClass X Bool) :
    littlestoneDimension (H ∪ ∅) ≤ littlestoneDimension H + 0 + 1 := by
  simpa only [littlestoneDimension_empty] using littlestoneDimension_union_le H ∅

-- Two concepts: dimension at most one, from the union bound.
example (f g : X → Bool) : littlestoneDimension ({f, g} : ConceptClass X Bool) ≤ 1 := by
  have h := littlestoneDimension_union_le ({f} : ConceptClass X Bool) {g}
  rw [Set.singleton_union] at h
  simpa [littlestoneDimension_singleton] using h

-- For a finite nonempty class, the dimension is a natural number `d` with `2 ^ d ≤ |H|`.
example {H : ConceptClass X Bool} (hH : H.Finite) (hne : H.Nonempty) :
    ∃ d : ℕ, littlestoneDimension H = d ∧ 2 ^ d ≤ H.ncard := by
  have h := littlestoneDimension_le_log_ncard hH
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) h)
  refine ⟨d, hd.symm, ?_⟩
  rw [← hd] at h
  have hdle : d ≤ Nat.log 2 H.ncard := by exact_mod_cast h
  have hpos : H.ncard ≠ 0 := ((Set.ncard_pos hH).mpr hne).ne'
  exact (Nat.pow_le_pow_right two_pos hdle).trans (Nat.pow_log_le_self 2 hpos)

end CSLibExtTest.MachineLearning.LittlestoneUnion
