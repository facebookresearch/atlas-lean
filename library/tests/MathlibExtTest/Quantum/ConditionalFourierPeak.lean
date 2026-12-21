/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Quantum.ConditionalFourierPeak

/-! # Conditional Fourier peaks for unequal fibers -/

namespace MathlibExtTest.ConditionalFourierPeak

open PeriodicFourierPeak

-- 64 is not a multiple of 15. The two observed residues correspond to different unit states.
example : fiberSize 64 15 0 = 5 := rfl
example : fiberSize 64 15 4 = 4 := rfl
#guard 15 * 47 % 64 == 1

-- A nonzero good residue, including a fiber shorter than the nominal ceiling.
example : 1 / (4 * Real.sqrt 15) ≤ ‖coefficient 64 15 4 47‖ :=
  conditional_peak (by decide) (by decide) (⟨47, by decide⟩ : Fin 64) (by decide)

-- At frequency zero all terms are in phase. This proves the two magnitudes can actually differ,
-- rather than merely testing the shared lower bound.
example : coefficient 64 15 0 0 = (5 : ℂ) / (Real.sqrt 320 : ℂ) := by
  norm_num [coefficient, fiberSize]

example : coefficient 64 15 4 0 = (4 : ℂ) / (Real.sqrt 256 : ℂ) := by
  norm_num [coefficient, fiberSize]

end MathlibExtTest.ConditionalFourierPeak
