/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MixedComplex.EndomorphismRealization.Basic
public import MathlibExt.Algebra.Homology.MixedComplex.JointCyclesZero
public import MathlibExt.Algebra.Homology.MixedComplex.ClosedRepresentativeClasses
public import Mathlib.CategoryTheory.Abelian.Images

/-!
# The representative obstruction is the coimage of the original endomorphism

For the actual boundary realization of d, B0 lands in the incoming chain
boundary in degree1. It therefore acts as zero on degree-zero homology.
The joint-cycle map is the inclusion of ker d into V after the canonical
homology charts. Its representative cokernel is consequently coimage d.
All charts and their projection laws are constructed from these operators.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace MixedComplex.EndomorphismRealization

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- B0 on chain cycles is the incoming boundary from2 to1, using the constant objects. -/
lemma cyclesB_zero_eq_boundary (V : C) (d : V ⟶ V) :
    (mixed V d).cyclesB 0 =
      (mixed V d).underlying.iCycles 0 ≫ (mixed V d).underlying.toCycles 2 1 := by
  apply (cancel_mono ((mixed V d).underlying.iCycles 1)).1
  rw [(mixed V d).cyclesB_iCycles, Category.assoc,
    HomologicalComplex.toCycles_i, mixed_d_two_one, mixed_B_zero]

/-- The actual mixed operator is zero on degree-zero chain homology. -/
lemma homologyB_zero (V : C) (d : V ⟶ V) : (mixed V d).homologyB 0 = 0 := by
  apply (cancel_epi ((mixed V d).underlying.homologyπ 0)).1
  rw [(mixed V d).homologyπ_homologyB, cyclesB_zero_eq_boundary, Category.assoc,
    HomologicalComplex.toCycles_comp_homologyπ, comp_zero, comp_zero]

/-- With no incoming degree-zero boundary, the homology projection is an isomorphism. -/
def cyclesHomologyZeroIso (V : C) (d : V ⟶ V) :
    (mixed V d).underlying.cycles 0 ≅ (mixed V d).underlying.homology 0 :=
  (mixed V d).underlying.isoHomologyπ 1 0 (by simp) (mixed_d_one_zero V d)

/-- Degree-zero homology identifies with the original object V. -/
def homologyZeroIso (V : C) (d : V ⟶ V) :
    (mixed V d).underlying.homology 0 ≅ V :=
  (cyclesHomologyZeroIso V d).symm ≪≫ (mixed V d).underlying.cycles₀Iso

/-- The homology chart carries the homology projection to the cycle inclusion. -/
@[reassoc]
lemma homologyπ_homologyZeroIso (V : C) (d : V ⟶ V) :
    (mixed V d).underlying.homologyπ 0 ≫ (homologyZeroIso V d).hom =
      (mixed V d).underlying.iCycles 0 := by
  change (mixed V d).underlying.homologyπ 0 ≫
    ((cyclesHomologyZeroIso V d).inv ≫ (mixed V d).underlying.iCycles 0) = _
  rw [← Category.assoc]
  change ((cyclesHomologyZeroIso V d).hom ≫ (cyclesHomologyZeroIso V d).inv) ≫
    (mixed V d).underlying.iCycles 0 = _
  rw [Iso.hom_inv_id, Category.id_comp]

/-- B-closed degree-zero homology identifies with V because the actual B map is zero. -/
def homologyBKernelZeroIso (V : C) (d : V ⟶ V) :
    homologyBKernel (mixed V d) 0 ≅ V := by
  letI : IsIso (kernel.ι ((mixed V d).homologyB 0)) := by
    rw [homologyB_zero]
    infer_instance
  exact asIso (kernel.ι ((mixed V d).homologyB 0)) ≪≫ homologyZeroIso V d

/-- The homology-kernel chart has its prescribed underlying projection. -/
lemma homologyBKernelZeroIso_hom (V : C) (d : V ⟶ V) :
    (homologyBKernelZeroIso V d).hom =
      kernel.ι ((mixed V d).homologyB 0) ≫ (homologyZeroIso V d).hom :=
  rfl

/-- Joint cycles identify with the actual kernel of d. -/
def jointKernelZeroIso (V : C) (d : V ⟶ V) :
    jointCycles (mixed V d) 0 ≅ kernel d := by
  change jointCycles (mixed V d) 0 ≅ kernel ((mixed V d).B 0)
  exact (zeroJointKernelIso (mixed V d)).symm

/-- The joint-kernel chart preserves the inclusion into V. -/
@[reassoc]
lemma jointKernelZeroIso_hom_ι (V : C) (d : V ⟶ V) :
    (jointKernelZeroIso V d).hom ≫ kernel.ι d =
      kernel.ι (jointCyclesArrow (mixed V d) 0) := by
  change (zeroJointKernelIso (mixed V d)).inv ≫ kernel.ι ((mixed V d).B 0) = _
  exact zeroJointKernelIso_inv_ι (mixed V d)

/-- The representative map becomes the native kernel inclusion under the actual charts. -/
lemma representative_kernel_square (V : C) (d : V ⟶ V) :
    jointToHomologyBKernel (mixed V d) 0 ≫ (homologyBKernelZeroIso V d).hom =
      (jointKernelZeroIso V d).hom ≫ kernel.ι d := by
  rw [homologyBKernelZeroIso_hom, ← Category.assoc, jointToHomologyBKernel_ι,
    Category.assoc, homologyπ_homologyZeroIso, jointToCycles_iCycles,
    jointKernelZeroIso_hom_ι]

/-- The actual representative obstruction is the native coimage of d. -/
def defectCoimageIso (V : C) (d : V ⟶ V) :
    closedRepresentativeDefect (mixed V d) 0 ≅ Abelian.coimage d :=
  cokernel.mapIso (jointToHomologyBKernel (mixed V d) 0) (kernel.ι d)
    (jointKernelZeroIso V d) (homologyBKernelZeroIso V d)
    (representative_kernel_square V d)

/-- The coimage isomorphism retains the original cokernel projection. -/
@[reassoc]
lemma defectCoimageIso_π (V : C) (d : V ⟶ V) :
    cokernel.π (jointToHomologyBKernel (mixed V d) 0) ≫ (defectCoimageIso V d).hom =
      (homologyBKernelZeroIso V d).hom ≫ Abelian.coimage.π d := by
  change cokernel.π (jointToHomologyBKernel (mixed V d) 0) ≫
    cokernel.map (jointToHomologyBKernel (mixed V d) 0) (kernel.ι d)
      (jointKernelZeroIso V d).hom (homologyBKernelZeroIso V d).hom
      (representative_kernel_square V d) =
    (homologyBKernelZeroIso V d).hom ≫ cokernel.π (kernel.ι d)
  simp only [cokernel.map, cokernel.π_desc]

/-- The original kernel inclusion identifies with the representative map through the charts. -/
lemma jointKernelZeroIso_inv_representative (V : C) (d : V ⟶ V) :
    (jointKernelZeroIso V d).inv ≫ jointToHomologyBKernel (mixed V d) 0 =
      kernel.ι d ≫ (homologyBKernelZeroIso V d).inv := by
  apply (cancel_mono (homologyBKernelZeroIso V d).hom).1
  rw [Category.assoc, representative_kernel_square,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The inverse coimage chart also retains the cokernel projection. -/
@[reassoc]
lemma defectCoimageIso_inv_π (V : C) (d : V ⟶ V) :
    Abelian.coimage.π d ≫ (defectCoimageIso V d).inv =
      (homologyBKernelZeroIso V d).inv ≫
        cokernel.π (jointToHomologyBKernel (mixed V d) 0) := by
  apply (cancel_mono (defectCoimageIso V d).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Category.assoc, defectCoimageIso_π,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

end MixedComplex.EndomorphismRealization
