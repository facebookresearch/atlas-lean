/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MixedComplex.ClosedRepresentativeClasses
public import MathlibExt.Algebra.Homology.MixedComplex.Functoriality

/-!
# Coefficient units and jointly closed representatives

A natural map from the identity to an additive coefficient endofunctor gives
an actual morphism of mixed complexes. It therefore transports the cokernel
obstruction to choosing a jointly closed representative. In module categories,
this transport is zero exactly when every image B-closed homology class admits
such a representative.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace MixedComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- An obstruction map is zero exactly when the induced homology-kernel map
lands in the kernel of the target obstruction projection. -/
lemma closedRepresentativeDefectMap_eq_zero_iff
    {M N : MixedComplex C} (f : M ⟶ N) (n : ℕ) :
    closedRepresentativeDefectMap f n = 0 ↔
      homologyBKernelMap f n ≫ cokernel.π (jointToHomologyBKernel N n) = 0 := by
  rw [← cancel_epi (cokernel.π (jointToHomologyBKernel M n)),
    closedRepresentativeDefectMap_π, comp_zero]

section Modules

variable {R : Type*} [Ring R]
  {M N : MixedComplex (ModuleCat.{v} R)}

/-- A transported obstruction class vanishes exactly when its image homology
class has a jointly closed representative. -/
lemma closedRepresentativeDefectMap_value_eq_zero_iff
    (f : M ⟶ N) (n : ℕ) (x : homologyBKernel M n) :
    closedRepresentativeDefectMap f n
        (cokernel.π (jointToHomologyBKernel M n) x) = 0 ↔
      JointlyRepresentable N n (homologyBKernelMap f n x) := by
  have h := congrArg
    (fun k : homologyBKernel M n ⟶ closedRepresentativeDefect N n => k x)
    (closedRepresentativeDefectMap_π f n)
  change closedRepresentativeDefectMap f n
      (cokernel.π (jointToHomologyBKernel M n) x) =
    cokernel.π (jointToHomologyBKernel N n) (homologyBKernelMap f n x) at h
  rw [h]
  exact representative_projection_eq_zero_iff N n _

/-- Obstruction transport is zero exactly when every image B-closed homology
class is jointly representable. -/
lemma closedRepresentativeDefectMap_eq_zero_iff_representable
    (f : M ⟶ N) (n : ℕ) :
    closedRepresentativeDefectMap f n = 0 ↔
      ∀ x : homologyBKernel M n,
        JointlyRepresentable N n (homologyBKernelMap f n x) := by
  rw [closedRepresentativeDefectMap_eq_zero_iff]
  constructor
  · intro h x
    have hx := congrArg
      (fun k : homologyBKernel M n ⟶ closedRepresentativeDefect N n => k x) h
    change cokernel.π (jointToHomologyBKernel N n)
      (homologyBKernelMap f n x) = 0 at hx
    exact (representative_projection_eq_zero_iff N n _).mp hx
  · intro h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change cokernel.π (jointToHomologyBKernel N n)
      (homologyBKernelMap f n x) = 0
    exact (representative_projection_eq_zero_iff N n _).mpr (h x)

end Modules

/-- A coefficient unit induces a natural map of the original mixed complexes,
using the existing identity-coefficient comparison. -/
def coefficientUnitMixedNat (F : C ⥤ C) [F.Additive] (η : 𝟭 C ⟶ F) :
    𝟭 (MixedComplex C) ⟶ F.mapMixedComplex :=
  (Functor.mapMixedComplexIdIso C).inv ≫ η.mapMixedComplex

/-- The actual mixed-complex map supplied by a coefficient unit. -/
def coefficientUnitMixedMap (F : C ⥤ C) [F.Additive] (η : 𝟭 C ⟶ F)
    (M : MixedComplex C) : M ⟶ F.mapMixedComplex.obj M :=
  (coefficientUnitMixedNat F η).app M

/-- The coefficient-unit map intertwines the original B with its coefficient
image; no separately chosen mixed operator is introduced. -/
@[reassoc]
lemma coefficientUnitMixedMap_B (F : C ⥤ C) [F.Additive] (η : 𝟭 C ⟶ F)
    (M : MixedComplex C) (n : ℕ) :
    (coefficientUnitMixedMap F η M).underlying.f n ≫ F.map (M.B n) =
      M.B n ≫ (coefficientUnitMixedMap F η M).underlying.f (n + 1) := by
  simpa only [Functor.mapMixedComplex_obj_B] using
    (coefficientUnitMixedMap F η M).comm_B n

/-- The unit mixed-complex maps are natural in the original mixed complex. -/
@[reassoc]
lemma coefficientUnitMixedMap_naturality (F : C ⥤ C) [F.Additive]
    (η : 𝟭 C ⟶ F) {M N : MixedComplex C} (f : M ⟶ N) :
    f ≫ coefficientUnitMixedMap F η N =
      coefficientUnitMixedMap F η M ≫ F.mapMixedComplex.map f :=
  (coefficientUnitMixedNat F η).naturality f

/-- A coefficient unit transports the existing representative obstruction. -/
def coefficientUnitDefectMap (F : C ⥤ C) [F.Additive] (η : 𝟭 C ⟶ F)
    (M : MixedComplex C) (n : ℕ) :
    closedRepresentativeDefect M n ⟶
      closedRepresentativeDefect (F.mapMixedComplex.obj M) n :=
  closedRepresentativeDefectMap (coefficientUnitMixedMap F η M) n

/-- The transported obstruction has the prescribed cokernel projection. -/
@[reassoc]
lemma coefficientUnitDefectMap_π (F : C ⥤ C) [F.Additive] (η : 𝟭 C ⟶ F)
    (M : MixedComplex C) (n : ℕ) :
    cokernel.π (jointToHomologyBKernel M n) ≫ coefficientUnitDefectMap F η M n =
      homologyBKernelMap (coefficientUnitMixedMap F η M) n ≫
        cokernel.π (jointToHomologyBKernel (F.mapMixedComplex.obj M) n) :=
  closedRepresentativeDefectMap_π (coefficientUnitMixedMap F η M) n

/-- Unit-induced obstruction transport is natural in mixed-complex maps. -/
lemma coefficientUnitDefectMap_naturality (F : C ⥤ C) [F.Additive]
    (η : 𝟭 C ⟶ F) {M N : MixedComplex C} (f : M ⟶ N) (n : ℕ) :
    closedRepresentativeDefectMap f n ≫ coefficientUnitDefectMap F η N n =
      coefficientUnitDefectMap F η M n ≫
        closedRepresentativeDefectMap (F.mapMixedComplex.map f) n := by
  unfold coefficientUnitDefectMap
  rw [← closedRepresentativeDefectMap_comp, ← closedRepresentativeDefectMap_comp,
    coefficientUnitMixedMap_naturality]

section ModuleUnits

variable {R : Type*} [Ring R]
  (F : ModuleCat.{v} R ⥤ ModuleCat.{v} R) [F.Additive]
  (η : 𝟭 (ModuleCat.{v} R) ⟶ F)

/-- The unit kills the entire representative obstruction exactly when every
image B-closed class has a jointly closed representative. -/
lemma coefficientUnitDefectMap_eq_zero_iff (M : MixedComplex (ModuleCat.{v} R))
    (n : ℕ) :
    coefficientUnitDefectMap F η M n = 0 ↔
      ∀ x : homologyBKernel M n,
        JointlyRepresentable (F.mapMixedComplex.obj M) n
          (homologyBKernelMap (coefficientUnitMixedMap F η M) n x) :=
  closedRepresentativeDefectMap_eq_zero_iff_representable
    (coefficientUnitMixedMap F η M) n

/-- The unit kills a particular obstruction class exactly when the corresponding
image B-closed class has a jointly closed representative. -/
lemma coefficientUnitDefectMap_value_eq_zero_iff
    (M : MixedComplex (ModuleCat.{v} R)) (n : ℕ) (x : homologyBKernel M n) :
    coefficientUnitDefectMap F η M n
        (cokernel.π (jointToHomologyBKernel M n) x) = 0 ↔
      JointlyRepresentable (F.mapMixedComplex.obj M) n
        (homologyBKernelMap (coefficientUnitMixedMap F η M) n x) :=
  closedRepresentativeDefectMap_value_eq_zero_iff (coefficientUnitMixedMap F η M) n x

end ModuleUnits

end MixedComplex
