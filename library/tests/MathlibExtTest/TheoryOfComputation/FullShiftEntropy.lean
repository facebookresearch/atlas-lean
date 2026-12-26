/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.TheoryOfComputation.FullShiftEntropy
import Mathlib.Algebra.Group.TypeTags.Finite

/-!
# Tests for entropy of the full shift

On the five-element group with the constant `Finset.univ` right Følner sequence, the full
shift over `Bool` has pattern entropy `Real.log 2`, the full shift over `Fin 3` has pattern
entropy `Real.log 3`, and the Boolean instance has positive entropy.

Source: T. Ceccherini-Silberstein and M. Coornaert, _The Garden of Eden theorem: old and
new_, [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), §5.2, immediately after
equation (5.12).
-/

namespace MathlibExtTest.TheoryOfComputation.FullShiftEntropy

/-- The full shift over `Bool` on the five-element group has pattern entropy `Real.log 2`. -/
private theorem fullShiftEntropy_bool_eq_log_two :
    Cslib.FolnerPatternEntropyWanted.patternEntropy
      (fun _ : ℕ => (Finset.univ : Finset (Multiplicative (ZMod 5))))
      (Set.univ : Set (Multiplicative (ZMod 5) → Bool)) = Real.log 2 := by
  have h := Cslib.FullShiftEntropyWanted.folner_full_shift_entropy_eq_log_card
    (A := Bool) (F := fun _ : ℕ => (Finset.univ : Finset (Multiplicative (ZMod 5))))
    RightFolner.isRightFolnerSequence_univ
  simpa [Fintype.card_bool] using h

/-- The full shift over `Fin 3` on the five-element group has pattern entropy `Real.log 3`. -/
private theorem fullShiftEntropy_fin3_eq_log_three :
    Cslib.FolnerPatternEntropyWanted.patternEntropy
      (fun _ : ℕ => (Finset.univ : Finset (Multiplicative (ZMod 5))))
      (Set.univ : Set (Multiplicative (ZMod 5) → Fin 3)) = Real.log 3 := by
  have h := Cslib.FullShiftEntropyWanted.folner_full_shift_entropy_eq_log_card
    (A := Fin 3) (F := fun _ : ℕ => (Finset.univ : Finset (Multiplicative (ZMod 5))))
    RightFolner.isRightFolnerSequence_univ
  simpa using h

/-- The Boolean full shift on the five-element group has positive pattern entropy. -/
private theorem fullShiftEntropy_bool_pos :
    0 < Cslib.FolnerPatternEntropyWanted.patternEntropy
      (fun _ : ℕ => (Finset.univ : Finset (Multiplicative (ZMod 5))))
      (Set.univ : Set (Multiplicative (ZMod 5) → Bool)) := by
  rw [fullShiftEntropy_bool_eq_log_two]
  exact Real.log_pos one_lt_two

end MathlibExtTest.TheoryOfComputation.FullShiftEntropy
