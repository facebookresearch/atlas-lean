/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.Transducers.CodedRationalRelation

/-! # Tests for recognizable subsets and transducer codes over fixed alphabets -/

namespace CSLibExtTest.Computability.Automata.Transducers.CodedRationalRelation

open Cslib.Automata

-- The whole monoid is recognizable, through the trivial monoid.
example : IsRecognizable (Set.univ : Set (FreeMonoid (Fin 2) × FreeMonoid (Fin 2))) := by
  refine ⟨Unit, inferInstance, inferInstance, 1, ?_⟩
  ext x
  exact ⟨fun _ => Set.mem_preimage.mpr (Set.mem_image_of_mem _ (Set.mem_univ x)),
    fun _ => Set.mem_univ x⟩

-- The empty subset is recognizable, through the trivial monoid.
example : IsRecognizable (∅ : Set (FreeMonoid (Fin 2) × FreeMonoid (Fin 2))) :=
  ⟨Unit, inferInstance, inferInstance, 1, by simp⟩

-- A code whose initial state is out of range presents no relation.
example (R : Set (FreeMonoid (Fin 2) × FreeMonoid (Fin 2))) :
    ¬ WordTransducer.CodesRelation 2 2 (0, 2, 2, 0, [], []) R := by
  rintro ⟨q, T, h, -⟩
  simp [WordTransducer.decode] at h

end CSLibExtTest.Computability.Automata.Transducers.CodedRationalRelation
