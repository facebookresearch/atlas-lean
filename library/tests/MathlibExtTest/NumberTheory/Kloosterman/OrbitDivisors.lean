/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Kloosterman.OrbitDivisors

/-! # Tests for powers of minimal polynomials -/

open MetaMathlibExt.Kloosterman Polynomial Finset
open scoped Classical

-- Over the field itself a linear relation suffices.
example (x : ZMod 3) : orbitPoly (ZMod 3) x = X - C x := by
  simp [orbitPoly, minpoly.eq_X_sub_C']

-- A repeated root contributes twice in the first two extension degrees.
noncomputable local instance (j : ℕ) : Fintype (GaloisField 2 (j + 1)) :=
  Fintype.ofFinite _

example :
    ∑ j ∈ range 2, #{x : GaloisField 2 (j + 1) | orbitPoly (ZMod 2) x ∣ X ^ 2} = 2 := by
  simpa using count_orbitPoly_dvd (K := ZMod 2) (fun j ↦ GaloisField 2 (j + 1))
    (fun _ ↦ GaloisField.finrank _ (Nat.succ_ne_zero _)) 2 (monic_X_pow 2) (by simp)
