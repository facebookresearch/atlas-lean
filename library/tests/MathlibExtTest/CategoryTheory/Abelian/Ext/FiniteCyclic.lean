/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Abelian.Ext.FiniteCyclic
import Mathlib.Data.ZMod.QuotientGroup

/-! # Tests for the cyclic Ext term in the cohomological universal coefficient theorem -/

open CategoryTheory CategoryTheory.Abelian AddCommGrpCat

local instance : HasExt.{1} AddCommGrpCat.{0} := HasExt.standard _

-- In particular this is not the zero group when the coefficient group is ℤ and n > 1.
noncomputable example (n : ℕ) (hn : 0 < n) : Ext.{1} (of (ZMod n)) (of ℤ) 1 ≃+ ZMod n :=
  (extOneZModEquivQuotient n hn (of ℤ)).trans <|
    (QuotientAddGroup.quotientAddEquivOfEq (Int.range_nsmulAddMonoidHom n)).trans
      (Int.quotientZMultiplesNatEquivZMod n)

-- Multiplication by the order of the cyclic group kills every extension class.
example (G : AddCommGrpCat.{0}) (x : Ext.{1} (of (ZMod 3)) G 1) : 3 • x = 0 := by
  let e := extOneZModEquivQuotient 3 (by decide) G
  apply e.injective
  rw [map_nsmul, map_zero]
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk'_surjective (nsmulAddMonoidHom (α := G) 3).range (e x)
  rw [← hy, ← map_nsmul]
  exact (QuotientAddGroup.eq_zero_iff _).2 ⟨y, rfl⟩

-- The map on coefficient groups is covariant: reduction sends the representative 5 to 1 mod 2.
example :
    ((extOneZModEquivQuotient 4 (by decide) (of ℤ)).symm (QuotientAddGroup.mk (5 : ℤ))).comp
        (Ext.mk₀ (ofHom (Int.castAddHom (ZMod 2)))) (add_zero 1) =
      (extOneZModEquivQuotient 4 (by decide) (of (ZMod 2))).symm
        (QuotientAddGroup.mk (1 : ZMod 2)) := by
  rw [extOneZModEquivQuotient_naturality]
  rfl
