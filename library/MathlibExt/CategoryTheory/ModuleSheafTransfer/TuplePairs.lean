/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.ModuleSheafTransfer.UnitPairs
public import MathlibExt.CategoryTheory.Sites.PresheafPi

/-!
# Finite tuples in type-valued inverse images

When inverse image on type-valued sheaves preserves finite products, the sheaf of finite tuples
of a presented target sheaf presents the inverse image of the source tuple sheaf. The unit acts
coordinatewise, including for tuples of length zero.
-/

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory CartesianMonoidalCategory
@[expose] public noncomputable section
namespace SheafOfModules.InverseImage.Tuples

universe v
open SheafOfModules.InverseImage

section Site
variable {E : Type 1} [Category.{v} E] {T : GrothendieckTopology E}

/-- The sheaf whose sections are finite tuples of sections of the given sheaf. -/
abbrev vec (X : Sheaf T (Type 1)) (n : ℕ) : Sheaf T (Type 1) where
  obj := Presheaf.pi (fun _ : Fin n => X.obj)
  property := (isSheaf_iff_isSheaf_of_type T _).2 fun {_} S hS =>
    Presheaf.pi_isSheafFor (fun _ : Fin n => X.obj) S.arrows (fun _ => X.property.isSheafFor S hS)

/-- The empty-tuple sheaf is terminal. -/
def nil (X : Sheaf T (Type 1)) : vec X 0 ≅ 𝟙_ _ where
  hom := toUnit _
  inv := ObjectProperty.homMk { app _ := ↾fun _ => Fin.elim0, naturality {_ _} _
      := ConcreteCategory.hom_ext _ _ fun _ => funext (fun i => i.elim0) }
  hom_inv_id := by
    ext U x
    change (Fin.elim0 : Fin 0 → X.obj.obj U) = x
    funext i
    exact i.elim0
  inv_hom_id := toUnit_unique _ _

/-- Separate the first coordinate of a nonempty tuple from its tail. -/
def split (X : Sheaf T (Type 1)) (n : ℕ) : vec X (n+1) ≅ X ⊗ vec X n :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun U =>
    (Fin.consEquiv (fun _ : Fin (n+1) => X.obj.obj U)).symm.toIso) (fun _ => rfl))

/-- Evaluate a finite tuple of sections at one coordinate. -/
def get (X : Sheaf T (Type 1)) {n : ℕ} (i : Fin n) : vec X n ⟶ X :=
  ObjectProperty.homMk { app _ := ↾fun v => v i, naturality {_ _} _ := rfl }
end Site

variable {C D : Type 1} [Category.{0} C] [Category.{1} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D} [F.IsContinuous J K]
  {P X : Sheaf J (Type 1)} {Q Y : Sheaf K (Type 1)}
local notation "L" => F.sheafPullback (Type 1) J K
local notation "R" => F.sheafPushforwardContinuous (Type 1) J K
local notation "A" => F.sheafAdjunctionContinuous (Type 1) J K

/-- Change the source and target of a carrier presentation along isomorphisms. -/
def reshape (j : UnitPair F P Q) (s : X ≅ P) (t : Q ≅ Y) : UnitPair F X Y where
  unit := s.hom ≫ j.unit ≫ (R).map t.hom
  comparison := (L).mapIso s ≪≫ j.comparison ≪≫ t
  fac := by
    rw [Iso.trans_hom, Iso.trans_hom, (R).map_comp, (R).map_comp, ← Category.assoc]
    change ((A).unit.app X ≫ (L ⋙ R).map s.hom) ≫ _ = _
    rw [← (A).unit.naturality, Category.assoc, ← Category.assoc ((A).unit.app P), j.fac]
    rfl

variable [PreservesFiniteProducts (F.sheafPullback (Type 1) J K)]

/-- The terminal sheaf is presented by the terminal sheaf on the source site. -/
def nilPair (F : C ⥤ D) [F.IsContinuous J K] [PreservesFiniteProducts (F.sheafPullback
    (Type 1) J K)] :
    UnitPair F (𝟙_ (Sheaf J (Type 1))) (𝟙_ (Sheaf K (Type 1))) :=
  ⟨𝟙 _, preservesTerminalIso _, toUnit_unique _ _⟩

/-- Finite tuples of a presented sheaf have a carrier presentation of the same arity. -/
def pair (j : UnitPair F P Q) : (n : ℕ) → UnitPair F (vec P n) (vec Q n)
  | 0 => reshape (nilPair F) (nil P) (nil Q).symm
  | n+1 => reshape (j.prod (pair j n)) (split P n) (split Q n).symm

/-- The unit for a finite tuple applies the individual unit at each coordinate. -/
theorem pair_unit (j : UnitPair F P Q) (n : ℕ) (U : Cᵒᵖ) (v : Fin n → P.obj.obj U) :
    (pair j n).unit.hom.app U v = fun i => j.unit.hom.app U (v i) := by
  induction n with
  | zero => exact funext (fun i => i.elim0)
  | succ k ih =>
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ l => exact congrFun (ih (fun i => v i.succ)) l

end SheafOfModules.InverseImage.Tuples
