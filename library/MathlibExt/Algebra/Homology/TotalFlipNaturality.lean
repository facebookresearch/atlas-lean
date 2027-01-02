/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.TotalComplexSymmetry

/-!
# Naturality of the native total-flip isomorphism

The native signed total-flip isomorphism commutes with every bicomplex
map. Its inverse has the corresponding square. The proof retains the
native total coprojections and the same total-shape symmetry units on
both sides.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HomologicalComplex₂

variable {C I₁ I₂ J : Type*} [Category* C] [Preadditive C]
  {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} (c : ComplexShape J)
  [TotalComplexShape c₁ c₂ c] [TotalComplexShape c₂ c₁ c]
  [TotalComplexShapeSymmetry c₁ c₂ c] [DecidableEq J]

local instance (K : HomologicalComplex₂ C c₁ c₂) [K.HasTotal c] :
    ((flipFunctor C c₁ c₂).obj K).HasTotal c := by
  change K.flip.HasTotal c
  infer_instance

variable {B B' : HomologicalComplex₂ C c₁ c₂} [B.HasTotal c] [B'.HasTotal c]

/-- The signed total-flip isomorphism preserves the actual total map. -/
@[reassoc]
theorem totalFlipIso_naturality (φ : B ⟶ B') :
    total.map ((flipFunctor C c₁ c₂).map φ) c ≫ (B'.totalFlipIso c).hom =
      (B.totalFlipIso c).hom ≫ total.map φ c := by
  let ψ : B.flip ⟶ B'.flip := (flipFunctor C c₁ c₂).map φ
  change total.map ψ c ≫ (B'.totalFlipIso c).hom =
    (B.totalFlipIso c).hom ≫ total.map φ c
  apply HomologicalComplex.hom_ext
  intro j
  simp only [HomologicalComplex.comp_f]
  apply HomologicalComplex₂.total.hom_ext
  intro i₂ i₁ h
  have h' : ComplexShape.π c₁ c₂ c (i₁, i₂) = j :=
    (ComplexShape.π_symm c₁ c₂ c i₁ i₂).symm.trans h
  have hcomponent : (ψ.f i₂).f i₁ = (φ.f i₁).f i₂ := rfl
  have hFlip :
      B.flip.ιTotal c i₂ i₁ j h ≫ (B.totalFlipIso c).hom.f j =
        ComplexShape.σ c₁ c₂ c i₁ i₂ • B.ιTotal c i₁ i₂ j h' :=
    ιTotal_totalFlipIso_f_hom B c i₁ i₂ j h
  have hFlip' :
      B'.flip.ιTotal c i₂ i₁ j h ≫ (B'.totalFlipIso c).hom.f j =
        ComplexShape.σ c₁ c₂ c i₁ i₂ • B'.ιTotal c i₁ i₂ j h' :=
    ιTotal_totalFlipIso_f_hom B' c i₁ i₂ j h
  have hMap :
      B.flip.ιTotal c i₂ i₁ j h ≫ ((total.map ψ c).f j ≫ (B'.totalFlipIso c).hom.f j) =
        (ψ.f i₂).f i₁ ≫ (B'.flip.ιTotal c i₂ i₁ j h ≫ (B'.totalFlipIso c).hom.f j) := by
    rw [← Category.assoc, ιTotal_map B.flip B'.flip ψ c i₂ i₁ j h, Category.assoc]
  have hSign :
      (ψ.f i₂).f i₁ ≫ (B'.flip.ιTotal c i₂ i₁ j h ≫ (B'.totalFlipIso c).hom.f j) =
        ComplexShape.σ c₁ c₂ c i₁ i₂ • ((φ.f i₁).f i₂ ≫ B'.ιTotal c i₁ i₂ j h') := by
    let v : (B.X i₁).X i₂ ⟶ (B'.X i₁).X i₂ := (ψ.f i₂).f i₁
    let f : (B.X i₁).X i₂ ⟶ (B'.X i₁).X i₂ := (φ.f i₁).f i₂
    let g : (B'.X i₁).X i₂ ⟶ (B'.total c).X j := B'.ιTotal c i₁ i₂ j h'
    let k : (B'.X i₁).X i₂ ⟶ (B'.total c).X j :=
      B'.flip.ιTotal c i₂ i₁ j h ≫ (B'.totalFlipIso c).hom.f j
    let u : ℤˣ := ComplexShape.σ c₁ c₂ c i₁ i₂
    have hv : v = f := hcomponent
    have hk : k = u • g := hFlip'
    have hComponent : v ≫ k = f ≫ k := congrArg (fun x => x ≫ k) hv
    have hCoprojection : f ≫ k = f ≫ (u • g) := congrArg (fun x => f ≫ x) hk
    have hLinear : f ≫ (u • g) = u • (f ≫ g) := Linear.comp_units_smul f u g
    change v ≫ k = u • (f ≫ g)
    exact Eq.trans hComponent (Eq.trans hCoprojection hLinear)
  have hTotal :
      ComplexShape.σ c₁ c₂ c i₁ i₂ • ((φ.f i₁).f i₂ ≫ B'.ιTotal c i₁ i₂ j h') =
        B.flip.ιTotal c i₂ i₁ j h ≫ ((B.totalFlipIso c).hom.f j ≫ (total.map φ c).f j) := by
    let p : (B.X i₁).X i₂ ⟶ (B.flip.total c).X j := B.flip.ιTotal c i₂ i₁ j h
    let q : (B.flip.total c).X j ⟶ (B.total c).X j := (B.totalFlipIso c).hom.f j
    let f : (B.X i₁).X i₂ ⟶ (B.total c).X j := B.ιTotal c i₁ i₂ j h'
    let g : (B.total c).X j ⟶ (B'.total c).X j := (total.map φ c).f j
    let k : (B.X i₁).X i₂ ⟶ (B'.total c).X j :=
      (φ.f i₁).f i₂ ≫ B'.ιTotal c i₁ i₂ j h'
    let u : ℤˣ := ComplexShape.σ c₁ c₂ c i₁ i₂
    have hMap' : f ≫ g = k := ιTotal_map B B' φ c i₁ i₂ j h'
    have hFlipComponent : p ≫ q = u • f := hFlip
    have hSignedMap : u • k = u • (f ≫ g) := congrArg (fun x => u • x) hMap'.symm
    have hLinear : (u • f) ≫ g = u • (f ≫ g) := Linear.units_smul_comp u f g
    have hPostcomp : (u • f) ≫ g = (p ≫ q) ≫ g :=
      congrArg (fun x => x ≫ g) hFlipComponent.symm
    have hAssoc : (p ≫ q) ≫ g = p ≫ (q ≫ g) := Category.assoc p q g
    change u • k = p ≫ (q ≫ g)
    exact Eq.trans hSignedMap (Eq.trans hLinear.symm (Eq.trans hPostcomp hAssoc))
  exact Eq.trans hMap (Eq.trans hSign hTotal)

@[reassoc]
theorem totalFlipIso_inv_naturality (φ : B ⟶ B') :
    total.map φ c ≫ (B'.totalFlipIso c).inv =
      (B.totalFlipIso c).inv ≫ total.map ((flipFunctor C c₁ c₂).map φ) c := by
  let ψ : B.flip ⟶ B'.flip := (flipFunctor C c₁ c₂).map φ
  change total.map φ c ≫ (B'.totalFlipIso c).inv =
    (B.totalFlipIso c).inv ≫ total.map ψ c
  have hnat : total.map ψ c ≫ (B'.totalFlipIso c).hom =
      (B.totalFlipIso c).hom ≫ total.map φ c :=
    totalFlipIso_naturality c φ
  apply (cancel_mono (B'.totalFlipIso c).hom).1
  calc
    (total.map φ c ≫ (B'.totalFlipIso c).inv) ≫ (B'.totalFlipIso c).hom = total.map φ c := by
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = (B.totalFlipIso c).inv ≫ ((B.totalFlipIso c).hom ≫ total.map φ c) := by
      simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    _ = (B.totalFlipIso c).inv ≫ (total.map ψ c ≫ (B'.totalFlipIso c).hom) :=
      congrArg (fun f : B.flip.total c ⟶ B'.total c => (B.totalFlipIso c).inv ≫ f) hnat.symm
    _ = ((B.totalFlipIso c).inv ≫ total.map ψ c) ≫ (B'.totalFlipIso c).hom :=
      (Category.assoc _ _ _).symm

end HomologicalComplex₂
