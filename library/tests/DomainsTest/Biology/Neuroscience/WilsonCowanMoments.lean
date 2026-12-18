/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.WilsonCowanMoments

open WantedExt.Biology.WilsonCowanStabilityWanted

-- For one population, the input current is `w ν + I`.
example (w : Matrix (Fin 1) (Fin 1) ℝ) (I ν : Fin 1 → ℝ) :
    input 1 w I ν 0 = w 0 0 * ν 0 + I 0 := by
  simp [input]

-- A diagonal correlation reads its own coordinate.
example (M : ℕ) (x : MomentIndex M → ℝ) (i : Fin M) :
    correlation M x i i = x (.inr ⟨(i, i), le_refl i⟩) := by
  simp [correlation]
