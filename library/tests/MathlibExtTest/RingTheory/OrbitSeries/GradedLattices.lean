/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.OrbitSeries.GradedLattices

open MathlibExt.OrbitSeries

-- An empty tuple contributes no Hilbert series, even for a nonzero input.
example {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
    (P : ℕ → Submodule k M) (h : ∀ m, FiniteDimensional k (P m)) :
    hilbert (shiftedPi (0 : Fin 0 → ℕ) P) = 0 := by
  rw [hilbert_shiftedPi _ h]
  simp

-- A single shifted factor recovers the correction term with the minus sign.
example {F : PowerSeries ℚ} {n : ℕ} {a b : ℚ} (h : PoleJet F n a b) (d : ℕ) :
    PoleJet (PowerSeries.X ^ d * F) n a (b - d * a) := by
  simpa using h.shifts (fun _ : Unit => d)
