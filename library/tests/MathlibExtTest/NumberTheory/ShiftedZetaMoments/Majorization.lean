/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.Majorization

/-! # Constant polynomials and the square of a single term -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMoments

example (P : Finset ℕ) :
    Majorizes 1 (fun _ => (1 : ℂ)) (fun _ : P → Fin 4 => 1) := by
  simpa using (Majorizes.const P (zero_le_one' ℝ)).mono zero_le_one

example (P : Finset ℕ) :
    Majorizes (2 * Real.log 3) (fun t => wave 3 t ^ 2)
      (fun w : P → Fin 4 => rootPhase 3 w ^ 2) := by
  simpa using (Majorizes.term P (n := 3) (by decide) 1).pow 2

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
