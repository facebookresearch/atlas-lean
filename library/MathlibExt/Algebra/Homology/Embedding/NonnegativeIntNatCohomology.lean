/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.Embedding.StupidTrunc

/-!
# Integer and natural cohomology of a nonnegative complex

Zero extension retains the natural complex's actual boundary at zero. Its
native homology-data comparison therefore works in every natural degree,
including degree zero. Strict support makes the actual stupid-truncation
inclusion invertible, yielding the comparison to the original integer complex.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

variable {D : Type u} [Category.{v} D] [Abelian D]

/-- An integer cochain complex in an abelian category whose terms vanish in every negative degree is
strictly supported on the natural degrees. -/
theorem isStrictlySupported_embeddingUpNat_of_negative_zero
    (K : CochainComplex D ℤ) (hz : ∀ i : ℤ, i < 0 → IsZero (K.X i)) :
    K.IsStrictlySupported ComplexShape.embeddingUpNat where
  isZero i hi := hz i (by
    by_contra h
    apply hi i.toNat
    change (i.toNat : ℤ) = i
    exact Int.toNat_of_nonneg (by omega))

variable (K : CochainComplex D ℤ)
  [K.IsStrictlySupported ComplexShape.embeddingUpNat]

/-- The actual supported extension isomorphism, followed by the native
extension cohomology comparison. It includes degree zero. -/
def nonnegativeIntNatHomologyIso (q : ℕ) :
    K.homology (q : ℤ) ≅ (K.restriction ComplexShape.embeddingUpNat).homology q :=
  (asIso (homologyMap (K.ιStupidTrunc ComplexShape.embeddingUpNat) (q : ℤ))).symm ≪≫
    (K.restriction ComplexShape.embeddingUpNat).extendHomologyIso
      ComplexShape.embeddingUpNat rfl

/-- The comparison retains the actual supported inclusion on cohomology. -/
@[reassoc]
theorem nonnegativeIntNatHomologyIso_inclusion (q : ℕ) :
    homologyMap (K.ιStupidTrunc ComplexShape.embeddingUpNat) (q : ℤ) ≫
        (K.nonnegativeIntNatHomologyIso q).hom =
      ((K.restriction ComplexShape.embeddingUpNat).extendHomologyIso
        ComplexShape.embeddingUpNat rfl).hom := by
  let inclusion := asIso (homologyMap (K.ιStupidTrunc ComplexShape.embeddingUpNat) (q : ℤ))
  let extension : (K.stupidTrunc ComplexShape.embeddingUpNat).homology (q : ℤ) ≅
      (K.restriction ComplexShape.embeddingUpNat).homology q :=
    (K.restriction ComplexShape.embeddingUpNat).extendHomologyIso ComplexShape.embeddingUpNat rfl
  have hHom : (K.nonnegativeIntNatHomologyIso q).hom = inclusion.inv ≫ extension.hom :=
    Iso.trans_hom inclusion.symm extension
  change inclusion.hom ≫ (K.nonnegativeIntNatHomologyIso q).hom = extension.hom
  exact Eq.trans (congrArg (fun m => inclusion.hom ≫ m) hHom)
    (inclusion.hom_inv_id_assoc extension.hom)

variable {K L : CochainComplex D ℤ}
  [K.IsStrictlySupported ComplexShape.embeddingUpNat]
  [L.IsStrictlySupported ComplexShape.embeddingUpNat]

/-- Naturality for the original integer complex map and its actual restriction. -/
@[reassoc]
theorem nonnegativeIntNatHomologyIso_naturality (f : K ⟶ L) (q : ℕ) :
    homologyMap f (q : ℤ) ≫ (L.nonnegativeIntNatHomologyIso q).hom =
      (K.nonnegativeIntNatHomologyIso q).hom ≫
        homologyMap (restrictionMap f ComplexShape.embeddingUpNat) q := by
  have h : homologyMap (stupidTruncMap f ComplexShape.embeddingUpNat) (q : ℤ) ≫
      homologyMap (L.ιStupidTrunc ComplexShape.embeddingUpNat) (q : ℤ) =
    homologyMap (K.ιStupidTrunc ComplexShape.embeddingUpNat) (q : ℤ) ≫
      homologyMap f (q : ℤ) := by
    rw [← homologyMap_comp, ιStupidTrunc_naturality, homologyMap_comp]
  apply (cancel_epi (homologyMap (K.ιStupidTrunc ComplexShape.embeddingUpNat) (q : ℤ))).1
  rw [← Category.assoc, ← h, Category.assoc, nonnegativeIntNatHomologyIso_inclusion,
    ← Category.assoc, nonnegativeIntNatHomologyIso_inclusion]
  exact extendHomologyIso_hom_naturality
    (restrictionMap f ComplexShape.embeddingUpNat) ComplexShape.embeddingUpNat rfl

/-- In degree zero, the same naturality square retains augmentation class maps. -/
@[reassoc]
theorem nonnegativeIntNatHomologyIso_zero_naturality (f : K ⟶ L) :
    homologyMap f 0 ≫ (L.nonnegativeIntNatHomologyIso 0).hom =
      (K.nonnegativeIntNatHomologyIso 0).hom ≫
        homologyMap (restrictionMap f ComplexShape.embeddingUpNat) 0 :=
  nonnegativeIntNatHomologyIso_naturality f 0

end HomologicalComplex
