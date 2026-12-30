/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.IntegralWalshSpectrumLattice
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (a : Finset (Fin n) → ℤ)
    (odd : ¬ (2:ℤ)^n ∣ ∑ T, a T) :
    ¬ ∀ X : Finset (Fin n), (2:ℤ)^n ∣ ∑ T : Finset (Fin n), a T*(-1)^(X∩T).card := by
  intro ok
  have z := ((integral_walsh_spectrum_lattice a).2.mp ok) ∅
  exact odd (by simpa using z)
