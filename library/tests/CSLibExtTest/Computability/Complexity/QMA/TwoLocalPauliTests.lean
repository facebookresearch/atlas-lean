/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.TwoLocalPauli
public import CSLibExt.Computability.Complexity.QMA.Hardness.ZeroPadding

/-!
# Tests: Pauli expansion of 2-local Hamiltonian terms

The label convention is checked on concrete terms: coordinate `0` of a label is the first bit of
the row and column pairs of the encoded matrix (qubit `i` of a term `(i, j, e)`), coordinate `1`
the second (qubit `j`).
-/

@[expose] public section

namespace CslibTest.Complexity.Classes.QMA.TwoLocalPauli

set_option autoImplicit false

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA

#print axioms re_pauliCoeff_termMatrix
#print axioms pauliCoeff_termMatrix
#print axioms embedTerm_eq_embedLocal
#print axioms embedTerm_eq_sum_pauliEmb
#print axioms sum_sq_termPauliCoeff_le
#print axioms sq_termPauliCoeff_le
#print axioms abs_termPauliCoeff_le
#print axioms sum_abs_termPauliCoeff_le
#print axioms termPauliCoeff_zero_zero
#print axioms ratCast_termPauliCoeff_zero_zero
#print axioms termPauliCoeff_zero_zero_nonneg
#print axioms re_star_dotProduct_embedTerm_mulVec
#print axioms embedTerm_eq_sum_pauliEmb_of_valid
#print axioms termPauliCoeff_bounds_of_valid
#print axioms re_star_dotProduct_embedTerm_mulVec_of_valid

/-- The encoded zero entry. -/
abbrev z0 : RatEnc × RatEnc := Hardness.zeroEntry

/-- Entries of `|0⟩⟨0| ⊗ |0⟩⟨0|`: a single `1` at position `0`. -/
def eZero : List (RatEnc × RatEnc) := ((false, 1, 1), (false, 0, 1)) :: List.replicate 15 z0

/-- Entries of `X ⊗ |0⟩⟨0| / 2` (`X` on the first bit): `1/2` at positions `2` and `8`. -/
def eX : List (RatEnc × RatEnc) :=
  [z0, z0, ((false, 1, 2), (false, 0, 1)), z0, z0, z0, z0, z0,
    ((false, 1, 2), (false, 0, 1)), z0, z0, z0, z0, z0, z0, z0]

/-- Entries of `|0⟩⟨0| ⊗ Y / 2` (`Y` on the second bit): `-i/2` at position `1`, `i/2` at
position `4`. -/
def eY : List (RatEnc × RatEnc) :=
  [z0, ((false, 0, 1), (true, 1, 2)), z0, z0, ((false, 0, 1), (false, 1, 2)), z0, z0, z0,
    z0, z0, z0, z0, z0, z0, z0, z0]

/-- `|00⟩⟨00| = (I + Z) ⊗ (I + Z) / 4`: the four `Z`-type labels have coefficient `1/4`. -/
example : ∀ a b, termPauliCoeff eZero a b = if a = 0 then 1 / 4 else 0 := by
  decide +kernel

/-- `X ⊗ (I + Z) / 4`: labels `X I` and `X Z`, with `X` at coordinate `0`. -/
example : ∀ a b, termPauliCoeff eX a b = if a = ![1, 0] ∧ b 0 = 0 then 1 / 4 else 0 := by
  decide +kernel

/-- `(I + Z) ⊗ Y / 4`: labels `I Y` and `Z Y`, with `Y = i X Z` at coordinate `1`. -/
example : ∀ a b, termPauliCoeff eY a b = if a = ![0, 1] ∧ b 1 = 1 then 1 / 4 else 0 := by
  decide +kernel

/-- The identity coefficient of `|00⟩⟨00|` is its trace over four. -/
example : termPauliCoeff eZero 0 0 = 1 / 4 := by
  decide +kernel

end CslibTest.Complexity.Classes.QMA.TwoLocalPauli
