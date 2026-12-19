/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MixedComplex.EndomorphismRealization.UnitObstruction
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Matrix vectors as representative-obstruction classes

The actual degree-zero homology-kernel chart gives a B-closed class for each
vector. Its representative obstruction is zero exactly when the original
endomorphism kills that vector. After a coefficient unit, the transported
obstruction is zero exactly when the unit kills the image of that vector
under the original endomorphism. These criteria use the actual coimage
quotients and kernel lifts, so tensor and matrix controls can use concrete
vectors without replacing the mixed-complex definitions.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v

namespace MixedComplex.EndomorphismRealization

variable {R : Type*} [Ring R]

/-- A coimage quotient point vanishes exactly when the original map kills the vector. -/
lemma coimagePoint_eq_zero_iff (V : ModuleCat.{v} R) (d : V ⟶ V) (x : V) :
    Abelian.coimage.π d x = 0 ↔ d x = 0 := by
  constructor
  · intro hx
    obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).mp
      (ShortComplex.cokernelSequence_exact (kernel.ι d)) x hx
    have h := congrArg (fun f => f z) (kernel.condition d)
    change d (kernel.ι d z) = 0 at h
    rw [hz] at h
    exact h
  · intro hx
    let z : kernel d := (ModuleCat.kernelIsoKer d).inv (⟨x, hx⟩ : d.hom.ker)
    have hz : kernel.ι d z = x := by
      have h := congrArg (fun f => f (⟨x, hx⟩ : d.hom.ker))
        (ModuleCat.kernelIsoKer_inv_kernel_ι d)
      exact h
    have h := congrArg (fun f => f z) (cokernel.condition (kernel.ι d))
    change Abelian.coimage.π d (kernel.ι d z) = 0 at h
    rw [hz] at h
    exact h

/-- The actual B-closed homology class corresponding to an original vector. -/
def representativeClass (V : ModuleCat.{v} R) (d : V ⟶ V) (x : V) :
    homologyBKernel (mixed V d) 0 :=
  (homologyBKernelZeroIso V d).inv x

/-- The actual representative-obstruction class of an original vector. -/
def obstructionClass (V : ModuleCat.{v} R) (d : V ⟶ V) (x : V) :
    closedRepresentativeDefect (mixed V d) 0 :=
  cokernel.π (jointToHomologyBKernel (mixed V d) 0) (representativeClass V d x)

/-- The actual obstruction chart sends the vector class to its coimage quotient. -/
lemma obstructionClass_coimage (V : ModuleCat.{v} R) (d : V ⟶ V) (x : V) :
    (defectCoimageIso V d).hom (obstructionClass V d x) = Abelian.coimage.π d x := by
  have h := congrArg (fun f => f ((homologyBKernelZeroIso V d).inv x))
    (defectCoimageIso_π V d)
  change (defectCoimageIso V d).hom
      (cokernel.π (jointToHomologyBKernel (mixed V d) 0)
        ((homologyBKernelZeroIso V d).inv x)) =
    Abelian.coimage.π d ((homologyBKernelZeroIso V d).hom
      ((homologyBKernelZeroIso V d).inv x)) at h
  have hi := congrArg (fun f => f x) (homologyBKernelZeroIso V d).inv_hom_id
  change (homologyBKernelZeroIso V d).hom
    ((homologyBKernelZeroIso V d).inv x) = x at hi
  rw [hi] at h
  exact h

/-- The obstruction of a vector is zero exactly when d kills that vector. -/
lemma obstructionClass_eq_zero_iff (V : ModuleCat.{v} R) (d : V ⟶ V) (x : V) :
    obstructionClass V d x = 0 ↔ d x = 0 := by
  have hi := (ModuleCat.mono_iff_injective (defectCoimageIso V d).hom).mp
    (by infer_instance)
  constructor
  · intro h
    apply (coimagePoint_eq_zero_iff V d x).mp
    rw [← obstructionClass_coimage, h, map_zero]
  · intro h
    apply hi
    rw [obstructionClass_coimage, (coimagePoint_eq_zero_iff V d x).mpr h, map_zero]

/-- A vector's B-closed class has a jointly closed representative exactly when d kills it. -/
lemma representativeClass_iff (V : ModuleCat.{v} R) (d : V ⟶ V) (x : V) :
    JointlyRepresentable (mixed V d) 0 (representativeClass V d x) ↔ d x = 0 := by
  rw [← representative_projection_eq_zero_iff]
  exact obstructionClass_eq_zero_iff V d x

/-- The actual obstruction class after applying a coefficient unit. -/
def transportedObstructionClass
    (F : ModuleCat.{v} R ⥤ ModuleCat.{v} R) [F.Additive]
    (η : 𝟭 (ModuleCat.{v} R) ⟶ F) (V : ModuleCat.{v} R) (d : V ⟶ V) (x : V) :
    closedRepresentativeDefect (F.mapMixedComplex.obj (mixed V d)) 0 :=
  coefficientUnitDefectMap F η (mixed V d) 0 (obstructionClass V d x)

/-- The target chart retains the coimage quotient of the coefficient-unit vector. -/
lemma transportedObstructionClass_coimage
    (F : ModuleCat.{v} R ⥤ ModuleCat.{v} R) [F.Additive]
    (η : 𝟭 (ModuleCat.{v} R) ⟶ F) (V : ModuleCat.{v} R) (d : V ⟶ V) (x : V) :
    (coefficientDefectCoimageIso F V d).hom (transportedObstructionClass F η V d x) =
      Abelian.coimage.π (F.map d) (η.app V x) := by
  have h := congrArg (fun f => f ((homologyBKernelZeroIso V d).inv x))
    (coefficientUnitDefectMap_projection F η V d)
  change (coefficientDefectCoimageIso F V d).hom
      (coefficientUnitDefectMap F η (mixed V d) 0
        (cokernel.π (jointToHomologyBKernel (mixed V d) 0)
          ((homologyBKernelZeroIso V d).inv x))) =
    Abelian.coimage.π (F.map d) (η.app V
      ((homologyBKernelZeroIso V d).hom ((homologyBKernelZeroIso V d).inv x))) at h
  have hi := congrArg (fun f => f x) (homologyBKernelZeroIso V d).inv_hom_id
  change (homologyBKernelZeroIso V d).hom
    ((homologyBKernelZeroIso V d).inv x) = x at hi
  rw [hi] at h
  exact h

/-- Pointwise coefficient-unit loss is exactly the original operator image killed by the unit. -/
lemma transportedObstructionClass_eq_zero_iff
    (F : ModuleCat.{v} R ⥤ ModuleCat.{v} R) [F.Additive]
    (η : 𝟭 (ModuleCat.{v} R) ⟶ F) (V : ModuleCat.{v} R) (d : V ⟶ V) (x : V) :
    transportedObstructionClass F η V d x = 0 ↔ η.app V (d x) = 0 := by
  have hi := (ModuleCat.mono_iff_injective (coefficientDefectCoimageIso F V d).hom).mp
    (by infer_instance)
  have hη := congrArg (fun f => f x) (unit_square F η V d)
  change η.app V (d x) = F.map d (η.app V x) at hη
  constructor
  · intro h
    have hv : Abelian.coimage.π (F.map d) (η.app V x) = 0 := by
      rw [← transportedObstructionClass_coimage, h, map_zero]
    exact hη.trans ((coimagePoint_eq_zero_iff (F.obj V) (F.map d) (η.app V x)).mp hv)
  · intro h
    apply hi
    rw [transportedObstructionClass_coimage, map_zero]
    exact (coimagePoint_eq_zero_iff (F.obj V) (F.map d) (η.app V x)).mpr
      (hη.symm.trans h)

end MixedComplex.EndomorphismRealization
