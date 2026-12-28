/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.HiddenTagResponseBlocks
import Mathlib.Tactic

/-!
# Tests for joint hidden tag blocks from separate paired-report surveys

## References

* [S. P. Vadhan, *Pseudorandomness* (§6.1.1, Definition 6.2, p. 169)][vadhan2012pseudorandomness]
-/

namespace HiddenTagResponseBlocksTest
open Matrix

-- A nonsingular stochastic factor can be put on either side of a replicate pair.
-- Coincident profiles hide that choice, but splitting the first two classes exposes it.
private def mix : Matrix (Fin 3) (Fin 3) ℚ := !![3/4,1/4,0; 1/4,3/4,0; 0,0,1]

example : mix * diagonal ![1,1,3] = diagonal ![1,1,3] * mix ∧
    (mix * diagonal ![1,2,3] : Matrix (Fin 3) (Fin 3) ℚ) 0 1 ≠
      (diagonal ![1,2,3] * mix : Matrix (Fin 3) (Fin 3) ℚ) 0 1 := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [mul_diagonal,diagonal_mul,mix]
  · norm_num [mul_diagonal,diagonal_mul,mix]

-- Exercise `recover` directly on a small identity-factor instance.
example : ¬Function.Injective (fun (_ : Fin 2) (_ : Unit) ↦ (0 : ℝ)) := by
  have h := MathlibExt.Probability.HiddenTagResponseBlocks.recover
    (X := Fin 2) (Y := Fin 2) (I := Fin 2) (J := Fin 2) (T := Unit)
    (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 1 (fun _ _ ↦ 0) (fun _ _ ↦ 0)
    (fun inj ↦ absurd (@inj 0 1 rfl) (by decide))
    ⟨1, by simp⟩ ⟨1, by simp⟩ ⟨1, by simp⟩ ⟨1, by simp⟩ rfl (fun _ ↦ rfl)
  exact h.2.2

end HiddenTagResponseBlocksTest
