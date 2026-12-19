/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeFunctorComplexLocalCoefficientReadout

/-!
# Actual original class points through local native homology charts

An original point is transported by the coefficient followed by the
native inverse homology chart. Native comparison naturality retains
original row maps, noninvertible coefficient transformations and
composition of coefficients. Faithfulness reflects zero of this
actual point. No class-lift or comparison-isomorphism outcome is given.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD uE vE

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (H : C ⥤ D) [H.Additive] {S T : ShortComplex C}
  [H.PreservesLeftHomologyOf S] [H.PreservesLeftHomologyOf T]
  {P : C}

/-- Original row maps commute with actual class-point transport through native local charts. -/
theorem nativeClassPoint_row_naturality (q : P ⟶ S.homology) (a : S ⟶ T) :
    (H.map q ≫ (S.mapHomologyIso H).inv) ≫ homologyMap (H.mapShortComplex.map a) =
      H.map (q ≫ homologyMap a) ≫ (T.mapHomologyIso H).inv := by
  rw [Category.assoc, ← mapHomologyIso_inv_naturality a H, H.map_comp]
  simp only [Category.assoc]

/--
Native faithful coefficient mapping reflects zero of the actual transported original class
point.
-/
theorem nativeClassPoint_zero_iff [H.Faithful] (q : P ⟶ S.homology) :
    H.map q ≫ (S.mapHomologyIso H).inv = 0 ↔ q = 0 := by
  constructor
  · intro h
    have hq : H.map q = 0 := by
      apply (cancel_mono (S.mapHomologyIso H).inv).mp
      simpa only [Category.zero_comp] using h
    apply H.map_injective
    simpa only [H.map_zero] using hq
  · intro h
    rw [h, H.map_zero, Category.zero_comp]

/-- Actual zero class points remain zero under every native local coefficient chart. -/
theorem nativeClassPoint_zero :
    H.map (0 : P ⟶ S.homology) ≫ (S.mapHomologyIso H).inv = 0 := by
  rw [H.map_zero, Category.zero_comp]

/-- Actual sums of original class points retain the native local coefficient chart. -/
theorem nativeClassPoint_add (q r : P ⟶ S.homology) :
    H.map (q + r) ≫ (S.mapHomologyIso H).inv =
      H.map q ≫ (S.mapHomologyIso H).inv + H.map r ≫ (S.mapHomologyIso H).inv := by
  rw [H.map_add, Preadditive.add_comp]

/-- Actual differences retain the same original native class-point chart. -/
theorem nativeClassPoint_sub (q r : P ⟶ S.homology) :
    H.map (q - r) ≫ (S.mapHomologyIso H).inv =
      H.map q ≫ (S.mapHomologyIso H).inv - H.map r ≫ (S.mapHomologyIso H).inv := by
  rw [H.map_sub, Preadditive.sub_comp]

/-- Original source precomposition commutes with native local class-point transport. -/
theorem nativeClassPoint_precomp {Q : C} (f : Q ⟶ P) (q : P ⟶ S.homology) :
    H.map (f ≫ q) ≫ (S.mapHomologyIso H).inv =
      H.map f ≫ (H.map q ≫ (S.mapHomologyIso H).inv) := by
  rw [H.map_comp, Category.assoc]

variable {G : C ⥤ D} [G.Additive]
  [G.PreservesLeftHomologyOf S]

/-- Arbitrary coefficient transformations retain the actual original native class-point square. -/
theorem nativeClassPoint_coefficient_naturality
    (a : H ⟶ G) (q : P ⟶ S.homology) :
    (H.map q ≫ (S.mapHomologyIso H).inv) ≫ homologyMap (S.mapNatTrans a) =
      a.app P ≫ (G.map q ≫ (S.mapHomologyIso G).inv) := by
  rw [homologyMap_mapNatTrans S a]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, a.naturality q, Category.assoc]

variable {E : Type uE} [Category.{vE} E] [Abelian E]
  (K : D ⥤ E) [K.Additive]
  [K.PreservesLeftHomologyOf (S.map H)]

/-- Actual iteration of coefficients equals the original composite native class-point transport. -/
theorem nativeClassPoint_coefficient_comp (q : P ⟶ S.homology) :
    K.map (H.map q ≫ (S.mapHomologyIso H).inv) ≫ ((S.map H).mapHomologyIso K).inv =
      (H ⋙ K).map q ≫ (S.mapHomologyIso (H ⋙ K)).inv := by
  rw [K.map_comp, mapHomologyIso_comp_inv S H K]
  simp only [Category.assoc]

end CategoryTheory.ShortComplex
