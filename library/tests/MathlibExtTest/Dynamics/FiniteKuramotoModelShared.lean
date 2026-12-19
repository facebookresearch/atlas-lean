/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.FiniteKuramotoModelShared

open WantedExt.Dynamics.FiniteKuramotoModel

-- With no coupling, each phase moves at its natural frequency.
example (N : ℕ) (omega θ : Fin N → ℝ) (i : Fin N) : kuramotoField N omega 0 θ i = omega i := by
  simp [kuramotoField]

-- In phase-locked states with equal phases, every oscillator moves at its natural frequency.
example (N : ℕ) (omega : Fin N → ℝ) (K c : ℝ) (i : Fin N) :
    kuramotoField N omega K (fun _ => c) i = omega i := by
  simp [kuramotoField]
