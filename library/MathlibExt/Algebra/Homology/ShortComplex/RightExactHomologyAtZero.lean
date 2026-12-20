/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Local right-exact comparisons for homology

Preserving the cokernel of the first arrow identifies the mapped opcycles with
the opcycles of the mapped short complex. When the outgoing arrow is zero,
the native homology inclusion is an isomorphism. These two canonical charts
give the homology comparison and its projection characteristic.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

open CategoryTheory Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable (F : C ⥤ D) [F.Additive] (S : ShortComplex C)
variable [PreservesColimit (parallelPair S.f 0) F]

/-- The native cokernel chart identifies the mapped opcycles. -/
def rightExactOpcyclesIso : F.obj S.opcycles ≅ (S.map F).opcycles :=
  F.mapIso S.opcyclesIsoCokernel ≪≫ PreservesCokernel.iso F S.f ≪≫
    (S.map F).opcyclesIsoCokernel.symm

/-- The comparison carries the original opcycles projection to its actual image. -/
@[reassoc (attr := simp)]
theorem rightExactOpcyclesIso_projection :
    F.map S.pOpcycles ≫ (rightExactOpcyclesIso F S).hom = (S.map F).pOpcycles := by
  calc
    F.map S.pOpcycles ≫ (rightExactOpcyclesIso F S).hom =
        F.map (S.pOpcycles ≫ S.opcyclesIsoCokernel.hom) ≫
          (PreservesCokernel.iso F S.f).hom ≫ (S.map F).opcyclesIsoCokernel.inv := by
      simp only [rightExactOpcyclesIso, Iso.trans_hom, Functor.mapIso_hom,
        Iso.symm_hom, F.map_comp, Category.assoc]
    _ = F.map (cokernel.π S.f) ≫ (PreservesCokernel.iso F S.f).hom ≫
        (S.map F).opcyclesIsoCokernel.inv := by
      simp [opcyclesIsoCokernel]
    _ = cokernel.π (F.map S.f) ≫ (S.map F).opcyclesIsoCokernel.inv := by
      rw [← Category.assoc, PreservesCokernel.π_iso_hom]
    _ = (S.map F).pOpcycles := by simp [opcyclesIsoCokernel]

/-- A zero outgoing arrow and preservation of the incoming cokernel give the native
homology comparison. -/
def rightExactHomologyIso (hg : S.g = 0) : F.obj S.homology ≅ (S.map F).homology :=
  F.mapIso (S.asIsoHomologyι hg) ≪≫ rightExactOpcyclesIso F S ≪≫
    ((S.map F).asIsoHomologyι (by simp [hg])).symm

/-- The right-exact comparison retains the native homology inclusion chart. -/
@[reassoc]
theorem rightExactHomologyIso_inclusion (hg : S.g = 0) :
    (rightExactHomologyIso F S hg).hom ≫ (S.map F).homologyι =
      F.map S.homologyι ≫ (rightExactOpcyclesIso F S).hom := by
  change (F.map S.homologyι ≫ (rightExactOpcyclesIso F S).hom ≫
      ((S.map F).asIsoHomologyι (by simp [hg])).inv) ≫ (S.map F).homologyι = _
  simp only [Category.assoc, asIsoHomologyι_inv_comp_homologyι, Category.comp_id]

/-- The actual homology projection determines the comparison on every cycle class. -/
@[reassoc]
theorem rightExactHomologyIso_projection (hg : S.g = 0) :
    F.map S.homologyπ ≫ (rightExactHomologyIso F S hg).hom =
      F.map S.iCycles ≫ (S.map F).pOpcycles ≫
        ((S.map F).asIsoHomologyι (by simp [hg])).inv := by
  apply (cancel_mono (S.map F).homologyι).1
  calc
    (F.map S.homologyπ ≫ (rightExactHomologyIso F S hg).hom) ≫
        (S.map F).homologyι =
        F.map (S.homologyπ ≫ S.homologyι) ≫ (rightExactOpcyclesIso F S).hom := by
      rw [Category.assoc, rightExactHomologyIso_inclusion F S hg]
      simp only [F.map_comp, Category.assoc]
    _ = F.map S.iCycles ≫ F.map S.pOpcycles ≫
        (rightExactOpcyclesIso F S).hom := by
      rw [homology_π_ι, F.map_comp]
      simp only [Category.assoc]
    _ = F.map S.iCycles ≫ (S.map F).pOpcycles := by
      rw [rightExactOpcyclesIso_projection]
    _ = (F.map S.iCycles ≫ (S.map F).pOpcycles ≫
        ((S.map F).asIsoHomologyι (by simp [hg])).inv) ≫ (S.map F).homologyι := by
      simp only [Category.assoc, asIsoHomologyι_inv_comp_homologyι, Category.comp_id]

/-- The inverse chart is characterized by the same actual homology inclusion. -/
@[reassoc]
theorem rightExactHomologyIso_inv_inclusion (hg : S.g = 0) :
    (rightExactHomologyIso F S hg).inv ≫ F.map S.homologyι ≫
        (rightExactOpcyclesIso F S).hom = (S.map F).homologyι := by
  rw [← rightExactHomologyIso_inclusion F S hg, Iso.inv_hom_id_assoc]

end CategoryTheory.ShortComplex
