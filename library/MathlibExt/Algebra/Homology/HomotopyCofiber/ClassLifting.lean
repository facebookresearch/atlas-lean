/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.ClassReadout

/-!
# Sharp lifting of coefficient cofiber classes

A class in the mapped cofiber comes from an original fixed-source class exactly
when its forward-chart value lies in the range of H.mapAddHom. Surjectivity of
this one Hom map is equivalent to surjectivity of the cofiber class readout.
Fullness is a sufficient condition, while the range criterion remains meaningful
for faithful nonfull coefficient functors. Precomposition respects this image.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace HomologicalComplex.CofiberCoefficients

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (H : C ⥤ D) [H.Additive]
  {A B : ChainComplex C ℤ} (φ : A ⟶ B) (i : ℤ)
  [H.PreservesLeftHomologyOf ((homotopyCofiber φ).sc i)] (P : C)

/-- A mapped class has an original lift exactly when its chart value is an actual functor image. -/
theorem class_lift_iff_mem_functor_range
    (b : H.obj P ⟶
      (homotopyCofiber ((H.mapHomologicalComplex (.down ℤ)).map φ)).homology i) :
    (∃ x : P ⟶ (homotopyCofiber φ).homology i, classReadout H φ i P x = b) ↔
      b ≫ (homologyCoefficientIso H φ i).hom ∈
        (H.mapAddHom : (P ⟶ (homotopyCofiber φ).homology i) →+ _).range := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, (classReadout_hom H φ i P x).symm⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    apply (cancel_mono (homologyCoefficientIso H φ i).hom).1
    rw [classReadout_hom]
    exact hx

/-- The actual cofiber class readout is surjective precisely when the fixed-source Hom map is. -/
theorem classReadout_surjective_iff_functor_hom :
    Function.Surjective (classReadout H φ i P) ↔
      Function.Surjective
        (H.mapAddHom : (P ⟶ (homotopyCofiber φ).homology i) →+ _) := by
  constructor
  · intro h b
    obtain ⟨x, hx⟩ := h (b ≫ (homologyCoefficientIso H φ i).inv)
    refine ⟨x, ?_⟩
    have hc := congrArg (fun f => f ≫ (homologyCoefficientIso H φ i).hom) hx
    change H.map x = b
    simpa only [classReadout_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id] using hc
  · intro h b
    obtain ⟨x, hx⟩ := h (b ≫ (homologyCoefficientIso H φ i).hom)
    refine ⟨x, ?_⟩
    apply (cancel_mono (homologyCoefficientIso H φ i).hom).1
    rw [classReadout_hom]
    exact hx

/-- A full coefficient functor lifts every class through this local cofiber chart. -/
theorem classReadout_surjective_of_full [H.Full] :
    Function.Surjective (classReadout H φ i P) := by
  apply (classReadout_surjective_iff_functor_hom H φ i P).2
  intro b
  refine ⟨H.preimage b, ?_⟩
  change H.map (H.preimage b) = b
  exact Functor.map_preimage H b

/-- A class outside the actual functor Hom range has no original lift. -/
theorem no_original_class_lift_of_not_mem
    (b : H.obj P ⟶
      (homotopyCofiber ((H.mapHomologicalComplex (.down ℤ)).map φ)).homology i)
    (hb : b ≫ (homologyCoefficientIso H φ i).hom ∉
      (H.mapAddHom : (P ⟶ (homotopyCofiber φ).homology i) →+ _).range) :
    ¬ ∃ x : P ⟶ (homotopyCofiber φ).homology i, classReadout H φ i P x = b := by
  exact fun h => hb ((class_lift_iff_mem_functor_range H φ i P b).1 h)

/-- Precomposing a lifted class preserves its original source lift. -/
theorem original_class_lift_precomp {Q : C} (u : Q ⟶ P)
    (b : H.obj P ⟶
      (homotopyCofiber ((H.mapHomologicalComplex (.down ℤ)).map φ)).homology i)
    (hb : ∃ x : P ⟶ (homotopyCofiber φ).homology i, classReadout H φ i P x = b) :
    ∃ y : Q ⟶ (homotopyCofiber φ).homology i,
      classReadout H φ i Q y = H.map u ≫ b := by
  obtain ⟨x, rfl⟩ := hb
  exact ⟨u ≫ x, classReadout_precomp H φ i P u x⟩

end HomologicalComplex.CofiberCoefficients
