/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.TheoryOfComputation.FolnerPatternEntropy

/-!
# Tests for the pattern entropy upper bound

Apply `Cslib.FolnerPatternEntropyWanted.folner_pattern_entropy_le_log_card` to the two-element group
with a two-symbol alphabet, for both all configurations and the proper nonempty set of
configurations whose value at the identity is zero.
-/

namespace MathlibExtTest.TheoryOfComputation.FolnerPatternEntropy

open Cslib.FolnerPatternEntropyWanted

example :
    patternEntropy (fun _ : ℕ ↦ (Finset.univ : Finset (Multiplicative (ZMod 2))))
      (Set.univ : Set (Multiplicative (ZMod 2) → Fin 2)) ≤ Real.log 2 := by
  simpa using folner_pattern_entropy_le_log_card (A := Fin 2)
    (fun _ : ℕ ↦ (Finset.univ : Finset (Multiplicative (ZMod 2))))
    RightFolner.isRightFolnerSequence_univ Set.univ Set.univ_nonempty

example :
    patternEntropy (fun _ : ℕ ↦ (Finset.univ : Finset (Multiplicative (ZMod 2))))
      {x : Multiplicative (ZMod 2) → Fin 2 | x 1 = 0} ≤ Real.log 2 := by
  simpa using folner_pattern_entropy_le_log_card (A := Fin 2)
    (fun _ : ℕ ↦ (Finset.univ : Finset (Multiplicative (ZMod 2))))
    RightFolner.isRightFolnerSequence_univ
    {x : Multiplicative (ZMod 2) → Fin 2 | x 1 = 0} ⟨fun _ ↦ 0, rfl⟩

example : ({x : Multiplicative (ZMod 2) → Fin 2 | x 1 = 0} : Set _) ≠ Set.univ := by
  intro h
  have hmem : (fun _ : Multiplicative (ZMod 2) ↦ (1 : Fin 2)) ∈
      {x : Multiplicative (ZMod 2) → Fin 2 | x 1 = 0} := by
    rw [h]
    trivial
  exact (by decide : (1 : Fin 2) ≠ 0) hmem

end MathlibExtTest.TheoryOfComputation.FolnerPatternEntropy
