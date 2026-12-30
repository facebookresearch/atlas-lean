/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.DeligneIllusie.AlternatingProducts

/-!
# Two maps to the flag complex

The augmentation starts at the prescribed de Rham complex with the
Frobenius action. The second map starts at the ordinary forms with zero
differential. Both maps are defined on presheaves before sheafification.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.DeligneIllusie

open CategoryTheory Opposite Raw

open _root_.AlgebraicGeometry PrimeFieldDeRham FrobeniusGeometry
open KaehlerDifferential ExteriorAlgebra

attribute [local instance] sectionAlgebra

variable {p : ℕ} [Fact p.Prime] {X : PrimeFieldScheme p}
    {S : LiftedBasis p X} {U V T : X.left.Opens} {q n : ℕ}

def flagAb (S : LiftedBasis p X) (n : ℕ) : X.left.Opensᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj U := AddCommGrpCat.of (space S U.unop n)
  map {U V} f := AddCommGrpCat.ofHom (AddMonoidHom.mk'
    (fun z => ⟨restrict (leOfHom f.unop) z.val, restrict_mem _ z.property⟩) (fun _ _ => rfl))
  map_id U := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z => Subtype.ext ?_)
    exact (restrict_self z.val)
  map_comp {U V W} f g := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z => Subtype.ext ?_)
    exact (restrict_restrict (leOfHom f.unop) (leOfHom g.unop) z.val).symm

instance flagModule (S : LiftedBasis p X) (n : ℕ) (U : X.left.Opensᵒᵖ) :
    Module ((X.left.presheaf ⋙ forget₂ _ RingCat).obj U) ((flagAb S n).obj U) :=
  inferInstanceAs (Module (sections X U.unop) (space S U.unop n))

def flags (S : LiftedBasis p X) (n : ℕ) :
    PresheafOfModulesOfCommRing X.left.presheaf :=
  PresheafOfModules.ofPresheaf (flagAb S n)
    (fun {_ _} f a z => Subtype.ext (restrict_smul (leOfHom f.unop) a z.val))

variable (S)

def differential (n : ℕ) : flags S n ⟶ flags S (n + 1) where
  app U := ModuleCat.ofHom
    { toFun := fun z => ⟨delta z.val, delta_mem z.property⟩
      map_add' := fun x y => Subtype.ext (delta_add x.val y.val)
      map_smul' := fun a z => Subtype.ext (delta_smul a z.val) }
  naturality {U V} f := by
    ext z
    exact Subtype.ext (restrict_delta (leOfHom f.unop) z.val).symm

theorem differential_square (n : ℕ) : differential S n ≫ differential S (n + 1) = 0 := by
  ext U z
  exact Subtype.ext (square z.val)

def total : CochainComplex (PresheafOfModulesOfCommRing X.left.presheaf) ℕ :=
  CochainComplex.of (flags S) (differential S) (differential_square S)

def ordinary (X : PrimeFieldScheme p) :
    CochainComplex (PresheafOfModulesOfCommRing X.left.presheaf) ℕ :=
  CochainComplex.of (formsPresheaf p X) (fun _ => 0) (fun _ => Limits.zero_comp)

def augmentAb (n : ℕ) : (frobeniusForms p X n).presheaf ⟶ flagAb S n where
  app U := AddCommGrpCat.ofHom (AddMonoidHom.mk'
    (fun z => ⟨aug S z.val, aug_mem z.property⟩)
    (fun x y => Subtype.ext (aug_add x.val y.val)))
  naturality U V f := by
    ext z
    exact Subtype.ext (restrict_aug (leOfHom f.unop) z.val).symm

def augment (n : ℕ) : frobeniusForms p X n ⟶ flags S n :=
  PresheafOfModules.homMk (augmentAb S n) fun U a z => by
    have h := aug_pow_smul (S := S) (X := X) (U := U.unop) a z.val
    rw [← primePowerEndomorphism_apply _ p
      (cast_eq_zero_of_isInCharacteristic (isInCharacteristic_of_over X) U.unop)] at h
    exact Subtype.ext h

def separate (n : ℕ) : formsPresheaf p X n ⟶ flags S n where
  app U := ModuleCat.ofHom ((splitMap S U.unop n).codRestrict _ (split_mem S))
  naturality {U V} f := by
    ext z
    exact Subtype.ext (split_restrict S z (leOfHom f.unop)).symm

def augmentation : (Differential.deRham p X).presheafComplex ⟶ total S :=
  CochainComplex.ofHom (fun n => augment S n) fun n => by
    change augment S n ≫ CochainComplex.of.d _ (differential S) n (n + 1) =
      CochainComplex.of.d _ (Differential.deRham p X).d n (n + 1) ≫ augment S (n + 1)
    rw [CochainComplex.of_d, CochainComplex.of_d]
    ext U z
    exact Subtype.ext (delta_aug z.val)

def splitting : ordinary X ⟶ total S :=
  CochainComplex.ofHom (fun n => separate S n) fun n => by
    change separate S n ≫ CochainComplex.of.d _ (differential S) n (n + 1) =
      CochainComplex.of.d (formsPresheaf p X) (fun _ => 0) n (n + 1) ≫ separate S (n + 1)
    rw [CochainComplex.of_d, CochainComplex.of_d, Limits.zero_comp]
    ext U z
    exact Subtype.ext (split_closed S z)

end MathlibExt.AlgebraicGeometry.DeligneIllusie
