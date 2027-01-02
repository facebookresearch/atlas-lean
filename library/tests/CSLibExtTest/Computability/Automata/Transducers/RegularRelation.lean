/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Computability.Automata.Transducers.RegularRelation
import Mathlib.Tactic

/-! # Tests for regular relations -/

namespace Cslib.Automata

-- The convolution of `ab` and `a` is `(a, a)(b, ⊥)`: the shorter word is padded with `⊥`.
example : convolution ![['a', 'b'], ['a']] = [![some 'a', some 'a'], ![some 'b', none]] := by
  decide

-- The convolution of a word with itself pairs each letter with itself.
example : convolution ![[0, 1, 1], [0, 1, 1]] =
    [![some 0, some 0], ![some 1, some 1], ![some 1, some 1]] := by
  decide

-- The convolution of the empty family of words is the empty word.
example : convolution (![] : Fin 0 → List ℕ) = [] := by
  decide

-- The length of a convolution is the length of the longest word.
example : (convolution ![[0], [0, 0, 0], []]).length = 3 := by
  decide

private def rejectAll : DFA (Fin 2 → Option Bool) Unit := ⟨fun _ _ ↦ (), (), ∅⟩

private def acceptAll (T : Type*) : DFA T Unit := ⟨fun _ _ ↦ (), (), Set.univ⟩

-- The empty relation is regular: no convolution needs to be accepted.
example : IsRegularRelation (∅ : Set (Fin 2 → List Bool)) := by
  refine ⟨Unit, inferInstance, rejectAll, ?_⟩
  ext u
  simp only [rejectAll, DFA.mem_accepts, Set.image_empty]
  exact ⟨fun h ↦ h, fun h ↦ h.elim⟩

-- The empty relation is recognizable, as the union of no products ...
example : IsRecognizableRelation (∅ : Set (Fin 2 → List Bool)) :=
  ⟨0, Fin.elim0, fun j ↦ j.elim0, by simp⟩

-- ... and so is the relation of all pairs, as a single product of the language of all words.
example : IsRecognizableRelation (Set.univ : Set (Fin 2 → List Bool)) := by
  refine ⟨1, fun _ _ ↦ ⊤, fun _ _ ↦ ⟨Unit, inferInstance, acceptAll Bool, ?_⟩, ?_⟩
  · ext u
    exact ⟨fun _ ↦ trivial, fun _ ↦ by simp [acceptAll, DFA.mem_accepts]⟩
  · ext w
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    exact ⟨0, fun _ ↦ trivial⟩

end Cslib.Automata
