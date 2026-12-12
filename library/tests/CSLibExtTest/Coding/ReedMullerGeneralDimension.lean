/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.ReedMullerGeneralDimension
import Mathlib.Algebra.Field.ZMod

open Cslib.CodingTheory.ReedMuller Module

-- At the field size the ordinary degree-three count (ten) already overcounts: on the ternary
-- grid the two pure cubes agree with the corresponding linear monomials. Of the nine reduced
-- exponent pairs, only (2,2) has total degree greater than three.
example : finrank (ZMod 3) (code (ZMod 3) (Fin 2) 3) = 8 := by
  rw [finrank_code_eq_reducedMonomialCount, ZMod.card]
  decide

-- The last missing reduced monomial enters at order four. Higher orders add no dimension.
example : finrank (ZMod 3) (code (ZMod 3) (Fin 2) 4) = 9 ∧
    finrank (ZMod 3) (code (ZMod 3) (Fin 2) 7) = 9 := by
  simp only [finrank_code_eq_reducedMonomialCount, ZMod.card]
  decide
