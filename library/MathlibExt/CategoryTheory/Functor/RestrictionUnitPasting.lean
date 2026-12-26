/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.CommSq
public import MathlibExt.CategoryTheory.Functor.RestrictionUnitCoefficient
public import MathlibExt.CategoryTheory.Functor.RestrictionUnitMappedSquare

/-!
# Comparison squares for a restriction and its coefficient map

The two given comparison squares compose across the middle isomorphism.
Applying a functor and using the two unit comparisons gives the transported
unit equation. A coefficient morphism can then be composed on the right.
-/

public section

namespace CategoryTheory.Functor

variable {B : Type*} [Category* B]
variable {T : Type*} [Category* T]
variable {E : Type*} [Category* E]

/-- Compose the two images through the same middle comparison. This is
`CategoryTheory.CommSq.horiz_comp` for the two comparison squares. -/
theorem map_comp_eq_of_middle_comparison (I : B ⥤ T)
    {K M L : B} {K' M' L' : T} (z : K ⟶ M) (w : M ⟶ L)
    (bK : I.obj K ⟶ K') (bM : I.obj M ≅ M') (bL : I.obj L ⟶ L')
    (r : K' ⟶ M') (p : M' ⟶ L')
    (hz : I.map z = bK ≫ r ≫ bM.inv)
    (hw : I.map w ≫ bL = bM.hom ≫ p) :
    I.map (z ≫ w) ≫ bL = bK ≫ r ≫ p := by
  rw [I.map_comp]
  exact (CommSq.horiz_comp ⟨(Iso.eq_comp_inv bM).1 (hz.trans (Category.assoc bK r bM.inv).symm)⟩
    ⟨hw⟩).w

/-- Paste the mapped comparison with the source and target units. -/
theorem restrictionUnit_comp_comparison (I : B ⥤ T) (H : T ⥤ E)
    {K M L : B} {K' M' L' : T} (z : K ⟶ M) (w : M ⟶ L)
    (bK : I.obj K ⟶ K') (bM : I.obj M ≅ M') (bL : I.obj L ≅ L')
    (r : K' ⟶ M') (p : M' ⟶ L')
    (hz : I.map z = bK ≫ r ≫ bM.inv)
    (hw : I.map w ≫ bL.hom = bM.hom ≫ p)
    {A A' : E} (u : A ⟶ H.obj (I.obj K)) (v : A' ⟶ H.obj (I.obj L)) (x : A ⟶ A')
    (u' : A ⟶ H.obj K') (v' : A' ⟶ H.obj L')
    (hu : u ≫ H.map bK = u') (hv : v ≫ H.map bL.hom = v')
    (hSquare : u' ≫ H.map (r ≫ p) = x ≫ v') :
    u ≫ (I ⋙ H).map (z ≫ w) = x ≫ v := by
  let t := I.map (z ≫ w)
  let b := H.map (r ≫ p)
  have hLift : t ≫ bL.hom = bK ≫ (r ≫ p) :=
    map_comp_eq_of_middle_comparison I z w bK bM bL.hom r p hz hw
  have hMap : H.map t ≫ (H.mapIso bL).hom = H.map bK ≫ b := (H.map_commSq ⟨hLift⟩).w
  exact restrictionUnit_of_mapped_square (H.map t) (H.map bK) (H.mapIso bL) b u v x u' v'
    hMap hu hv hSquare

/-- Append the original coefficient map using naturality of its target unit. This is
`CategoryTheory.CommSq.horiz_comp` for the two unit squares. -/
theorem restrictionUnit_comp_coefficient (R : B ⥤ T) (H : T ⥤ E)
    {K L M : B} {S : T} (z : S ⟶ R.obj K) (p : K ⟶ L) (t : L ⟶ M)
    {A A' A'' : E} (u : A ⟶ H.obj S) (v : A' ⟶ H.obj (R.obj L))
    (w : A'' ⟶ H.obj (R.obj M)) (x : A ⟶ A') (y : A' ⟶ A'')
    (h₁ : u ≫ H.map (z ≫ R.map p) = x ≫ v)
    (h₂ : v ≫ H.map (R.map t) = y ≫ w) :
    u ≫ H.map (z ≫ R.map (p ≫ t)) = x ≫ y ≫ w := by
  rw [map_restriction_append_coefficient, ← Category.assoc x]
  exact (CommSq.horiz_comp ⟨h₁.symm⟩ ⟨h₂.symm⟩).w.symm

end CategoryTheory.Functor
