/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HasseDavenport
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.NormNum

open Module

-- Composing norm lifts agrees with a single lift, including at zero.
example {F E L R : Type*} [Field F] [Field E] [Field L] [CommMonoidWithZero R]
    [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
    [FiniteDimensional F E] [FiniteDimensional E L] [FiniteDimensional F L] (χ : MulChar F R) :
    (χ.normLift E).normLift L = χ.normLift L := by
  apply MulChar.ext'
  intro x
  simp [Algebra.norm_norm]

noncomputable section

local notation "F₄" => GaloisField 2 2
local instance : Fintype F₄ := Fintype.ofFinite _

-- Both characters trivial: over the quadratic extension of the smallest field the two sides
-- would be -3 and 1. The exclusion in the lifting theorem is necessary.
example : -gaussSum ((1 : MulChar (ZMod 2) ℤ).normLift F₄)
      ((1 : AddChar (ZMod 2) ℤ).compAddMonoidHom (Algebra.trace (ZMod 2) F₄).toAddMonoidHom) ≠
    (-gaussSum (1 : MulChar (ZMod 2) ℤ) (1 : AddChar (ZMod 2) ℤ)) ^ finrank (ZMod 2) F₄ := by
  have hm : (1 : MulChar (ZMod 2) ℤ).normLift F₄ = 1 := by
    ext x
    rw [MulChar.normLift_apply, MulChar.one_apply (x.isUnit.map (Algebra.norm (ZMod 2))),
      MulChar.one_apply x.isUnit]
  have ha : (1 : AddChar (ZMod 2) ℤ).compAddMonoidHom
      (Algebra.trace (ZMod 2) F₄).toAddMonoidHom = 1 := by ext; simp
  rw [hm, ha, gaussSum_one_one, gaussSum_one_one, Nat.card_units, Nat.card_units,
    GaloisField.card 2 2 (by decide), GaloisField.finrank 2 (by decide), Nat.card_zmod]
  decide

local notation "F₉" => GaloisField 3 2
local instance : Fintype F₉ := Fintype.ofFinite _
private abbrev η : MulChar (ZMod 3) ℂ := (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)

-- In degree two over F₃ the base quadratic Gauss sum has square -3. The lifted sum is +3.
example :
    gaussSum (η.normLift F₉)
      (ZMod.stdAddChar.compAddMonoidHom (Algebra.trace (ZMod 3) F₉).toAddMonoidHom) = 3 := by
  have hm : η (-1) = -1 := by
    have h : ¬IsSquare (-1 : ZMod 3) := by decide
    simp [η, MulChar.ringHomComp_apply, quadraticChar_neg_one_iff_not_isSquare.mpr h]
  have hη : η ≠ 1 := by
    intro e
    rw [e, MulChar.one_apply isUnit_neg_one] at hm
    norm_num at hm
  have h := gaussSum_hasseDavenport F₉ η ZMod.stdAddChar (.inl hη)
  rw [GaloisField.finrank _ (by decide), neg_sq,
    gaussSum_sq hη ((quadraticChar_isQuadratic _).comp _) (ZMod.isPrimitive_stdAddChar _), hm,
    ZMod.card] at h
  simpa using congrArg Neg.neg h

-- One trivial multiplicative character is allowed in the Jacobi lifting identity.
example {F R : Type*} (E : Type*) [Field F] [Field E] [Algebra F E] [Fintype F] [Fintype E]
    [CommRing R] [IsDomain R] (χ : MulChar F R) (hχ : χ ≠ 1) :
    jacobiSum ((1 : MulChar F R).normLift E) (χ.normLift E) = -1 := by
  have h := jacobiSum_hasseDavenport E 1 χ (.inr hχ)
  simpa [jacobiSum_one_nontrivial hχ] using congrArg Neg.neg h

end
