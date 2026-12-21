/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.RegularSequence
import Mathlib.RingTheory.Finiteness.Basic

namespace MetaMathlibExt

example : IsKRegularSequence 2 (fun _ => (5 : ℤ)) := isKRegularSequence_const le_rfl 5

example : ¬ IsKRegularSequence 1 (fun _ => (0 : ℤ)) := fun h => by
  have := h.two_le
  omega

example {R : Type*} [CommRing R] (c : R) :
    IsKRegularSequenceOver 2 (fun _ => c) := by
  refine ⟨le_rfl, Submodule.fg_span ?_⟩
  apply Set.Finite.subset (Set.finite_singleton (fun _ : ℕ => c))
  rintro g ⟨e, i, -, rfl⟩
  rfl

example {R : Type*} [CommRing R] (f : ℕ → R) : ¬ IsKRegularSequenceOver 1 f := by
  intro h
  exact (by decide : ¬ 2 ≤ (1 : ℕ)) h.1

example (k : ℕ) (f : ℕ → ℤ) : IsKRegularSequenceOver k f ↔ IsKRegularSequence k f := Iff.rfl

end MetaMathlibExt
