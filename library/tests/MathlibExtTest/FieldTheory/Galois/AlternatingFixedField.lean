/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.Galois.AlternatingFixedField

/-! Tests for the square-discriminant criterion and the degree-zero fixed field. -/

open Polynomial IntermediateField MathlibExt.FieldTheory

variable {F S : Type*} [Field F] [Field S] [Algebra F S] [NeZero (2 : F)]

-- The square test directly on the image of the Galois group.
example {f : F[X]} (hm : f.Monic) (hs : f.Separable) [f.IsSplittingField F S]
    (r : Fin f.natDegree ≃ f.rootSet S) :
    let _ : Fact (f.map (algebraMap F S)).Splits := ⟨IsSplittingField.splits S f⟩
    let ρ := r.symm.permCongrHom.toMonoidHom.comp
      ((Gal.galActionHom f S).comp (Gal.restrict f S))
    ρ.range ≤ alternatingGroup (Fin f.natDegree) ↔
      ∃ a : F, algebraMap F S (a ^ 2) = (∏ i, ∏ j ∈ Finset.Ioi i, ((r i : S) - r j)) ^ 2 := by
  have h := fixedField_comap_alternatingGroup hm hs r
  exact h.2.1.trans h.2.2

-- The constant monic polynomial has no roots, so the product is empty.
example [IsSplittingField F S (1 : F[X])] :
    let f : F[X] := 1
    let _ : Fact (f.map (algebraMap F S)).Splits := ⟨IsSplittingField.splits S f⟩
    let r := (Fintype.equivFinOfCardEq
      (card_rootSet_eq_natDegree separable_one (IsSplittingField.splits S f))).symm
    let ρ := r.symm.permCongrHom.toMonoidHom.comp
      ((Gal.galActionHom f S).comp (Gal.restrict f S))
    fixedField ((alternatingGroup (Fin f.natDegree)).comap ρ) = ⊥ := by
  intro f hsplit r ρ
  have : IsEmpty (Fin f.natDegree) := by rw [show f = 1 from rfl, natDegree_one]; infer_instance
  simpa only [Finset.prod_of_isEmpty, adjoin_one] using
    (fixedField_comap_alternatingGroup monic_one separable_one r).1
