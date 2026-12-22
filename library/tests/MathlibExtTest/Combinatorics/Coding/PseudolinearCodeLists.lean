/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Combinatorics.Coding.PseudolinearCodeLists
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation

/-! # Three evaluations using only two random bits -/

namespace MathlibExtTest.Combinatorics.Coding.PseudolinearCodeLists

open MathlibExt.Combinatorics.Coding.PseudolinearCodeLists Matrix Finset

private abbrev B := ZMod 2
private abbrev Mat := Matrix (Fin 1) (Fin 2) B
private def h : Fin 3 → Fin 2 → B := ![![1, 0], ![0, 1], ![1, 1]]

-- Each pair of distinct ordinary labels takes every prescribed pair of output bits on
-- exactly one of the four matrices. But 001 cannot occur as a triple: the third bit is
-- the sum of the first two, so the three evaluations are not jointly independent.
example : (∀ i j : Fin 3, i ≠ j → ∀ x y : B,
    (univ.filter (fun A : Mat ↦ (A *ᵥ h i) 0 = x ∧ (A *ᵥ h j) 0 = y)).card = 1) ∧
    (univ.filter (fun A : Mat ↦ (A *ᵥ h 0) 0 = 0 ∧ (A *ᵥ h 1) 0 = 0 ∧ (A *ᵥ h 2) 0 = 1)).card =
      0 := by decide +kernel

-- At radius zero and list limit two, only the zero matrix fails. It sends all four labels,
-- including the designated zero label, to zero. Every other matrix splits the labels 2+2.
example : (badMatrices h 1 0 2).card = 1 := by decide +kernel

-- For just the two standard columns at output length four, the bound for an oversized
-- radius-zero list is 1/16. Here every restricted family is part of the standard basis.
example : ((badMatrices (Pi.basisFun B (Fin 2)) 4 0 2).card : ℝ) /
    Fintype.card (Matrix (Fin 4) (Fin 2) B) ≤ 1 / 16 := by
  have hi (S : Finset (Fin 2)) : LinearIndependent B (fun j : S ↦ Pi.basisFun B (Fin 2) j.val) :=
    (Pi.basisFun B (Fin 2)).linearIndependent.comp Subtype.val Subtype.val_injective
  have hb := bad_fraction_le (Pi.basisFun B (Fin 2)) 4 0 2 (fun S _ ↦ hi S)
  norm_num [ZMod.card, Nat.choose] at hb ⊢
  exact hb

end MathlibExtTest.Combinatorics.Coding.PseudolinearCodeLists
