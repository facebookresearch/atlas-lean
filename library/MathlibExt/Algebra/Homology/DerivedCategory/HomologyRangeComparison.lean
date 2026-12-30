/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions are adapted from AxiomMath/Stacks,
StacksFrontier/Algebra/Homology/DerivedCategory/Ext/Basic/ExtOneAndVanishing.lean
commit ea58435651f8d008abd1b5ec5e534e75a56957bb.
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.SingleDegreeHom
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure

import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
import MathlibExt.Algebra.Homology.DerivedCategory.TruncGELTSingle

/-!
# Homology reads morphisms between separated cohomological ranges
-/

@[expose] public noncomputable section

namespace DerivedCategory

section

open CategoryTheory Category Limits Pretriangulated Triangulated TStructure

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]

/-- Let `X`, `Z` be objects of `D(𝒜)` with `X` in degrees `≤ a` and `Z` in degrees `≥ a`.
Then taking homology in degree `a` is a bijection
`Hom_{D(𝒜)}(X, Z) → Hom_𝒜(H^a(X), H^a(Z))`. -/
public theorem bijective_homologyFunctor_map_of_isLE_of_isGE (X Z : DerivedCategory C) (a : ℤ)
    [X.IsLE a] [Z.IsGE a] :
    Function.Bijective (fun f : X ⟶ Z ↦ (homologyFunctor C a).map f) := by
  have hUle : t.IsLE ((t.truncGE a).obj X) a :=
    t.isLE_of_iso ((t.truncGTIsoTruncGE (a - 1) a (by omega)).app X) a
  have hUle' : t.IsLE ((t.truncGE a).obj X) (a + 1 - 1) :=
    t.isLE_of_le _ a _ (by omega)
  have hVge : t.IsGE ((t.truncLT (a + 1)).obj Z) a :=
    t.isGE_of_iso ((t.truncLEIsoTruncLT a (a + 1) rfl).app Z) a
  -- the two comparison maps induce isomorphisms on `H^a`
  have hp := isIso_homologyMap_truncGEπ_app a a le_rfl X
  have hi := isIso_homologyMap_truncLTι_app (a + 1) a (by omega) Z
  -- `Hom(τ_{≥a}X, τ_{<a+1}Z) ≅ Hom(X, Z)`
  have hα : Function.Bijective
      (fun h : (t.truncGE a).obj X ⟶ (t.truncLT (a + 1)).obj Z ↦
        h ≫ (t.truncLTι (a + 1)).app Z) :=
    ⟨fun _ _ hh ↦ t.to_truncLT_obj_ext hh,
      fun f ↦ ⟨t.liftTruncLT f a (a + 1) rfl, t.liftTruncLT_ι f a (a + 1) rfl⟩⟩
  have hβ : Function.Bijective
      (fun k : (t.truncGE a).obj X ⟶ Z ↦ (t.truncGEπ a).app X ≫ k) :=
    ⟨fun _ _ hk ↦ t.from_truncGE_obj_ext hk, fun f ↦ ⟨t.descTruncGE f a, t.π_descTruncGE f a⟩⟩
  refine (Function.Bijective.of_comp_iff _ (hβ.comp hα)).mp ?_
  have key : ((fun f : X ⟶ Z ↦ (homologyFunctor C a).map f) ∘
      ((fun k : (t.truncGE a).obj X ⟶ Z ↦ (t.truncGEπ a).app X ≫ k) ∘
        (fun h : (t.truncGE a).obj X ⟶ (t.truncLT (a + 1)).obj Z ↦
          h ≫ (t.truncLTι (a + 1)).app Z))) =
      (fun k : (homologyFunctor C a).obj ((t.truncGE a).obj X) ⟶
          (homologyFunctor C a).obj ((t.truncLT (a + 1)).obj Z) ↦
        (homologyFunctor C a).map ((t.truncGEπ a).app X) ≫ k ≫
          (homologyFunctor C a).map ((t.truncLTι (a + 1)).app Z)) ∘
        (fun g : (t.truncGE a).obj X ⟶ (t.truncLT (a + 1)).obj Z ↦
          (homologyFunctor C a).map g) := by
    funext g
    simp
  rw [key]
  exact ((asIso ((homologyFunctor C a).map ((t.truncGEπ a).app X))).symm.homCongr
    (asIso ((homologyFunctor C a).map ((t.truncLTι (a + 1)).app Z)))).bijective.comp
    (bijective_homologyFunctor_map a _ _ inferInstance inferInstance inferInstance inferInstance)

/-- Let `𝒜` be an abelian category and let `X`, `Y` be objects of `D(𝒜)` such that
`H^i(X) = 0` for `i > a` and `H^j(Y) = 0` for `j < b`. If `n + a = a'` and `a' ≤ b`, then taking
homology in degree `a`,
`Ext^n_𝒜(X, Y) = Hom_{D(𝒜)}(X, Y⟦n⟧) → Hom_𝒜(H^a(X), H^{a'}(Y))`,
is bijective. For `a' < b` the target is the zero group, so this says that
`Ext^n_𝒜(X, Y) = 0` for `n < b - a`; for `a' = b` it is the identification
`Ext^{b - a}_𝒜(X, Y) = Hom_𝒜(H^a(X), H^b(Y))`. -/
public theorem bijective_homologyFunctor_shiftMap_of_isLE_of_isGE
    (X Y : DerivedCategory C) (a b n a' : ℤ) [X.IsLE a] [Y.IsGE b]
    (ha' : n + a = a') (hab : a' ≤ b) :
    Function.Bijective (fun f : ShiftedHom X Y n ↦
      ((homologyFunctor C 0).shiftMap f a a' ha' :
        (homologyFunctor C a).obj X ⟶ (homologyFunctor C a').obj Y)) := by
  have : (Y⟦n⟧).IsGE (b - n) := t.isGE_shift Y b n (b - n) (by omega)
  have : (Y⟦n⟧).IsGE a := t.isGE_of_ge _ a (b - n) (by omega)
  change Function.Bijective (fun f : X ⟶ Y⟦n⟧ ↦
    ((homologyFunctor C 0).shiftMap f a a' ha' :
      (homologyFunctor C a).obj X ⟶ (homologyFunctor C a').obj Y))
  have key : (fun f : X ⟶ Y⟦n⟧ ↦
      ((homologyFunctor C 0).shiftMap f a a' ha' :
        (homologyFunctor C a).obj X ⟶ (homologyFunctor C a').obj Y)) =
      (fun k : (homologyFunctor C a).obj X ⟶ (homologyFunctor C a).obj (Y⟦n⟧) ↦
        k ≫ ((homologyFunctor C 0).shiftIso n a a' ha').hom.app Y) ∘
        (fun f : X ⟶ Y⟦n⟧ ↦ (homologyFunctor C a).map f) := rfl
  rw [key]
  exact (Iso.homToEquiv (((homologyFunctor C 0).shiftIso n a a' ha').app Y)).bijective.comp
    (bijective_homologyFunctor_map_of_isLE_of_isGE X (Y⟦n⟧) a)

end

end DerivedCategory
