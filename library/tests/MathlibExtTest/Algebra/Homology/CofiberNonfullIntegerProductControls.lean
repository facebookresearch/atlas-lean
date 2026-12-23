/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.ZeroSource
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# A faithful nonfull coefficient functor misses a cofiber class

Take the regular module over ℤ×ℤ and restrict to the diagonal integer scalars.
The additive coordinate swap is integer-linear but not ℤ×ℤ-linear. The zero-source
cofiber of the single regular module has homology equal to that module. Its local
coefficient chart carries the swap to a mapped cofiber class with no original
fixed-source lift. Faithfulness makes the original class readout injective,
while this explicit class witnesses failure of surjectivity.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace CofiberNonfullIntegerProductControls

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open HomologicalComplex.CofiberCoefficients
open scoped ZeroObject

/-- The coefficient ring has two independent integer idempotents. -/
abbrev R := ℤ × ℤ

/-- Original morphisms are linear over both integer coordinates. -/
abbrev C := ModuleCat.{0} R

/-- Target morphisms are only integer-linear. -/
abbrev D := ModuleCat.{0} ℤ

/-- The original fixed source is the regular product-ring module. -/
abbrev P : C := ModuleCat.of R R

/-- The coefficient functor forgets to the diagonal integer scalar action. -/
abbrev H : C ⥤ D := ModuleCat.restrictScalars (algebraMap ℤ R)

/-- The coordinate swap is a genuine target-category endomorphism. -/
def swap : H.obj P ⟶ H.obj P := ModuleCat.ofHom
  { toFun := fun x => (x.2, x.1)
    map_add' := by intro x y; rfl
    map_smul' := by
      intro n x
      change ((algebraMap ℤ R n).2 * x.2, (algebraMap ℤ R n).1 * x.1) =
        ((algebraMap ℤ R n).1 * x.2, (algebraMap ℤ R n).2 * x.1)
      rfl }

/-- Swap fixes the regular unit. -/
theorem swap_one : swap.hom (1 : R) = (1 : R) := by
  rfl

/-- Swap interchanges the two distinct integer idempotents. -/
theorem swap_first : swap.hom ((1, 0) : R) = ((0, 1) : R) := by
  rfl

/-- No original product-ring-linear endomorphism has swap as its coefficient image. -/
theorem swap_no_original_lift : ¬ ∃ f : P ⟶ P, H.map f = swap := by
  rintro ⟨f, hf⟩
  have h1 := congrArg (fun g : H.obj P ⟶ H.obj P => g.hom (1 : R)) hf
  have he := congrArg (fun g : H.obj P ⟶ H.obj P => g.hom ((1, 0) : R)) hf
  change f.hom (1 : R) = (1 : R) at h1
  change f.hom ((1, 0) : R) = ((0, 1) : R) at he
  have hs := f.hom.map_smul ((1, 0) : R) (1 : R)
  change f.hom ((1, 0) * (1 : R)) = ((1, 0) : R) * f.hom (1 : R) at hs
  rw [mul_one, h1, he, mul_one] at hs
  exact (by decide : ((0, 1) : R) ≠ (1, 0)) hs

/-- The target swap lies outside the actual fixed-source functor Hom range. -/
theorem swap_not_mem_range :
    swap ∉ (H.mapAddHom : (P ⟶ P) →+ (H.obj P ⟶ H.obj P)).range := by
  rintro ⟨f, hf⟩
  exact swap_no_original_lift ⟨f, hf⟩

/-- The original target complex is concentrated in integer degree zero. -/
abbrev K : ChainComplex C ℤ := (HomologicalComplex.single C (.down ℤ) 0).obj P

/-- The arrow with zero source retains this nonzero target complex. -/
def arrow : (0 : ChainComplex C ℤ) ⟶ K := 0

/-- Original zero-source cofiber homology identifies with the regular product module. -/
def originalHomologyIso : (homotopyCofiber arrow).homology 0 ≅ P :=
  zeroSourceHomologyIso K 0 ≪≫ singleObjHomologySelfIso (.down ℤ) 0 P

/-- The local coefficient chart identifies mapped cofiber homology with the underlying module. -/
def mappedHomologyIso :
    (homotopyCofiber ((H.mapHomologicalComplex (.down ℤ)).map arrow)).homology 0 ≅ H.obj P :=
  zeroSourceCoefficientHomologyIso H K 0 ≪≫
    H.mapIso (singleObjHomologySelfIso (.down ℤ) 0 P)

/-- Swap is read as a concrete class in the mapped cofiber homology. -/
def missedClass :
    H.obj P ⟶ (homotopyCofiber ((H.mapHomologicalComplex (.down ℤ)).map arrow)).homology 0 :=
  swap ≫ mappedHomologyIso.inv

/-- The target chart reads this class as the target swap. -/
theorem missedClass_readout : missedClass ≫ mappedHomologyIso.hom = swap := by
  rw [missedClass, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Original class readout followed by the target chart is an original functor image. -/
theorem originalClass_target_readout (x : P ⟶ (homotopyCofiber arrow).homology 0) :
    classReadout H arrow 0 P x ≫ mappedHomologyIso.hom =
      H.map (x ≫ originalHomologyIso.hom) := by
  let coefficient :
      (homotopyCofiber ((H.mapHomologicalComplex (.down ℤ)).map arrow)).homology 0 ≅
        H.obj ((homotopyCofiber arrow).homology 0) := homologyCoefficientIso H arrow 0
  let zeroSource : (homotopyCofiber arrow).homology 0 ≅ K.homology 0 :=
    zeroSourceHomologyIso K 0
  let singleDegree : K.homology 0 ≅ P := singleObjHomologySelfIso (.down ℤ) 0 P
  change classReadout H arrow 0 P x ≫
      ((coefficient.hom ≫ H.map zeroSource.hom) ≫ H.map singleDegree.hom) =
    H.map (x ≫ (zeroSource.hom ≫ singleDegree.hom))
  have hReadout : classReadout H arrow 0 P x ≫ coefficient.hom = H.map x :=
    classReadout_hom H arrow 0 P x
  calc
    _ = (classReadout H arrow 0 P x ≫ coefficient.hom) ≫
        H.map (zeroSource.hom ≫ singleDegree.hom) := by
      simp only [Category.assoc, Functor.map_comp]
    _ = H.map x ≫ H.map (zeroSource.hom ≫ singleDegree.hom) :=
      congrArg (fun f => f ≫ H.map (zeroSource.hom ≫ singleDegree.hom)) hReadout
    _ = _ := (H.map_comp x (zeroSource.hom ≫ singleDegree.hom)).symm

/-- The explicit mapped cofiber class has no original fixed-source lift. -/
theorem missedClass_no_lift :
    ¬ ∃ x : P ⟶ (homotopyCofiber arrow).homology 0, classReadout H arrow 0 P x = missedClass := by
  rintro ⟨x, hx⟩
  apply swap_no_original_lift
  refine ⟨x ≫ originalHomologyIso.hom, ?_⟩
  rw [← originalClass_target_readout, hx, missedClass_readout]

/-- The original class map remains injective despite this missing target class. -/
theorem original_readout_injective : Function.Injective (classReadout H arrow 0 P) :=
  classReadout_injective H arrow 0 P

/-- The same readout is not surjective. -/
theorem original_readout_not_surjective : ¬ Function.Surjective (classReadout H arrow 0 P) := by
  intro h
  exact missedClass_no_lift (h missedClass)

/-- Faithfulness does not imply that every mapped cofiber class has an original lift. -/
example : Function.Injective (classReadout H arrow 0 P) ∧
    ¬ Function.Surjective (classReadout H arrow 0 P) :=
  ⟨original_readout_injective, original_readout_not_surjective⟩

end CofiberNonfullIntegerProductControls

