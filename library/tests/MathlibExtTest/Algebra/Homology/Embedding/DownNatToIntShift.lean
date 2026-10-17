/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module


import MathlibExt.Algebra.Homology.Embedding.DownNatToIntShift

/-!
# Shifted downward Nat-to-Int embedding tests

Public-contract checks for a negative lower bound, range and off-range
objects, reconstruction, homology, exactness, and map/homotopy coherence.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace HomologicalComplex.DownNatToIntShiftTests

example : (ComplexShape.embeddingDownNatToIntShift (-2)).f 0 = -2 := by
  rfl

example : (ComplexShape.embeddingDownNatToIntShift (-2)).f 3 = 1 := by
  norm_num

example :
    (∀ n : ℕ, (ComplexShape.embeddingDownNatToIntShift (-2)).f n ≠ -3) := by
  exact (ComplexShape.notMem_range_embeddingDownNatToIntShift_iff (-2) (-3)).2
    (by omega)

section RestrictionOnly

variable {D : Type u} [Category.{v} D] [HasZeroMorphisms D]

/-- Restriction does not require a chosen zero object. -/
example : ChainComplex D ℤ ⥤ ChainComplex D ℕ :=
  ComplexShape.embeddingDownNatToIntShiftRestrictionFunctor D (-2)

end RestrictionOnly

section SupportedReconstruction

variable {D : Type u} [Category.{v} D] [HasZeroMorphisms D]
  [HasZeroObject D]

/-- Strict support reconstructs a complex without abelian or homology
assumptions. -/
example (K : ChainComplex D ℤ)
    (hb : ∀ i : ℤ, i < -2 → IsZero (K.X i)) :
    (K.restriction (ComplexShape.embeddingDownNatToIntShift (-2))).extend
        (ComplexShape.embeddingDownNatToIntShift (-2)) ≅ K :=
  restrictExtendDownNatToIntShiftIso K (-2) hb

/-- The reconstruction formula includes the lower-bound degree `n = 0`. -/
example (K : ChainComplex D ℤ)
    (hb : ∀ i : ℤ, i < -2 → IsZero (K.X i)) :
    (restrictExtendDownNatToIntShiftIso K (-2) hb).hom.f (-2) =
      (K.stupidTruncXIso (i := 0) (i' := (-2 : ℤ))
        (ComplexShape.embeddingDownNatToIntShift (-2)) rfl).hom := by
  simpa using restrictExtendDownNatToIntShiftIso_hom_f K (-2) hb 0

example (K : ChainComplex D ℤ)
    (hb : ∀ i : ℤ, i < -2 → IsZero (K.X i)) (n : ℕ) :
    (restrictExtendDownNatToIntShiftIso K (-2) hb).inv.f (-2 + n) =
      (K.stupidTruncXIso
        (ComplexShape.embeddingDownNatToIntShift (-2)) rfl).inv :=
  restrictExtendDownNatToIntShiftIso_inv_f K (-2) hb n

example {K L : ChainComplex D ℤ} (φ : K ⟶ L)
    (hK : ∀ i : ℤ, i < -2 → IsZero (K.X i))
    (hL : ∀ i : ℤ, i < -2 → IsZero (L.X i)) :
    stupidTruncMap φ (ComplexShape.embeddingDownNatToIntShift (-2)) ≫
        (restrictExtendDownNatToIntShiftIso L (-2) hL).hom =
      (restrictExtendDownNatToIntShiftIso K (-2) hK).hom ≫ φ :=
  restrictExtendDownNatToIntShiftIso_hom_naturality φ (-2) hK hL

end SupportedReconstruction

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A stalk shifted from nonnegative degree zero to integer degree `-2`. -/
noncomputable def negativeTwoStalk (X : C) : ChainComplex C ℤ :=
  ((ChainComplex.single₀ C).obj X).extend
    (ComplexShape.embeddingDownNatToIntShift (-2))

example (X : C) : (negativeTwoStalk X).X (-2) ≅ X :=
  extendDownNatToIntShiftXIso ((ChainComplex.single₀ C).obj X) (-2) 0 ≪≫
    HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 X

example (X : C) : IsZero ((negativeTwoStalk X).X (-3)) :=
  isZero_extendDownNatToIntShift_X_lt
    ((ChainComplex.single₀ C).obj X) (-2) (-3) (by omega)

example (X : C) : IsZero ((negativeTwoStalk X).X (-1)) :=
  (HomologicalComplex.isZero_single_obj_X
      (ComplexShape.down ℕ) 0 X 1 (by omega)).of_iso
    (extendDownNatToIntShiftXIso
      ((ChainComplex.single₀ C).obj X) (-2) 1)

example (X : C) :
    (negativeTwoStalk X).homology (-2) ≅
      ((ChainComplex.single₀ C).obj X).homology 0 :=
  homologyIsoExtendDownNatToIntShift
    ((ChainComplex.single₀ C).obj X) (-2) 0

example (X : C) :
    (negativeTwoStalk X).cycles (-2) ≅
      ((ChainComplex.single₀ C).obj X).cycles 0 :=
  cyclesIsoExtendDownNatToIntShift
    ((ChainComplex.single₀ C).obj X) (-2) 0

example {K L M : ChainComplex C ℕ} (f : K ⟶ L) (g : L ⟶ M) :
    extendMap (f ≫ g) (ComplexShape.embeddingDownNatToIntShift (-2)) =
      extendMap f (ComplexShape.embeddingDownNatToIntShift (-2)) ≫
        extendMap g (ComplexShape.embeddingDownNatToIntShift (-2)) := by
  simp

example (K : ChainComplex C ℕ) :
    extendMap (𝟙 K) (ComplexShape.embeddingDownNatToIntShift (-2)) = 𝟙 _ := by
  simp

example (K : ChainComplex C ℤ)
    (hb : ∀ i : ℤ, i < -2 → IsZero (K.X i)) :
    (K.restriction (ComplexShape.embeddingDownNatToIntShift (-2))).extend
        (ComplexShape.embeddingDownNatToIntShift (-2)) ≅ K :=
  restrictExtendDownNatToIntShiftIso K (-2) hb

example (K : ChainComplex C ℤ)
    (hb : ∀ i : ℤ, i < -2 → IsZero (K.X i)) (n : ℕ) :
    (K.restriction
        (ComplexShape.embeddingDownNatToIntShift (-2))).homology n ≅
      K.homology (-2 + n) :=
  homologyIsoRestrictDownNatToIntShift K (-2) hb n

example (S : ShortComplex (ChainComplex C ℕ)) :
    (S.map ((ComplexShape.embeddingDownNatToIntShift (-2)).extendFunctor C)).ShortExact ↔
      S.ShortExact :=
  ShortComplex.ShortExact.map_embeddingDownNatToIntShiftExtend_iff S (-2)

example {K L : ChainComplex C ℕ} {f g : K ⟶ L} (h : Homotopy f g) :
    (Homotopy.extendDownNatToIntShiftEquiv (-2)).symm
        ((Homotopy.extendDownNatToIntShiftEquiv (-2)) h) = h :=
  Equiv.symm_apply_apply _ h

end HomologicalComplex.DownNatToIntShiftTests

end
