/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`library/MathlibExt/CategoryTheory/DGSource/DGYoneda.lean` (ATLAS port of
`TauCeti/CategoryTheory/DG/Yoneda.lean`):
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Tau Ceti contributors
-/
module

public import MathlibExt.Condensed.SolidOverconvergentRHModels

/-!
# Hom from the local Frobenius coefficient unit

`fpUnitHomFunctor` sends each Frobenius object to its Hom module from the coefficient
unit and acts by postcomposition in every degree.

Code adapted from `dgPostcompHom` and `dgYoneda` in `MathlibExt.CategoryTheory.DGSource.DGYoneda`.
-/

namespace WantedExt.AlgebraicGeometry.SolidFrobeniusComparison

open CategoryTheory Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.IntegerDGRestriction
open MathlibExt.AlgebraicGeometry.AffineUntiltingGeometry
open MathlibExt.Condensed
open LocalSolidCoefficientModels SolidTorsionFrobeniusModels SolidWeakPerfectModels
open FrobeniusModuleHomModels FrobeniusCoefficientUnit SolidFpScalarModels
open SolidOverconvergentRHModels

variable (p : ℕ) [Fact p.Prime] (P : AffineUntilting p)
  (π : Pseudouniformizer p P) (h : π.element ∣ (p : P.pair.plus))
  (M : TorsionModel p P π) (F : FrobeniusModel p P π h M)
  (E : Enhancement p P π h M F) (U : UnitInductionModel p P π M)
  (A : CompactUnit p P π h M F U) (V : AlmostUnit p P π h M F U A)
  (S : FpScalarModel p P π) (B : UnitFunctor p P π h M F E U A V S)

set_option backward.isDefEq.respectTransparency false in
/-- The right adjoint is literal Hom from the fixed unit, with all original postcomposition maps. -/
@[expose] public noncomputable def fpUnitHomFunctor : UnitHomFunctor p P π h M F B := by
  let K := Integers.{1}
  letI := E.category
  let H := unitHomModule p P π h M F B
  let T := EnrichedFunctor.op (V := Cochains K) B.functor
  let post (X Y : PhiObject p P π h M F) (n : ℤ) :
      DGHom K n X Y →ₗ[K] DGHom K n (H X) (H Y) :=
    (DGFunctor.dgHomEquiv K (H X) (H Y) n).symm.toLinearMap ∘ₗ
      LinearMap.codRestrict (DGFunctor.natTransSubmodule (H X) (H Y) n)
        (LinearMap.pi fun x ↦ dgPostcomp K (T.obj x) (X := X) (X' := Y) n) (by
          intro a
          refine DGFunctor.mem_natTransSubmodule.2 (DGFunctor.isNatural_iff.2 ?_)
          intro x y i f
          simpa only [LinearMap.pi_apply, H, unitHomModule, T, EnrichedFunctor.comp_dgMap] using!
            dgComp_dgMap_dgPostcomp K (T.dgMap i f) a rfl (add_comm n i))
  have app {X Y : PhiObject p P π h M F} {n : ℤ} (a : DGHom K n X Y)
      (x : (SourceCoefficient p P)ᵒᵖ) :
      DGFunctor.dgApp K n x (post X Y n a) = dgPostcomp K (T.obj x) n a :=
    DGFunctor.dgApp_dgHomEquiv_symm_apply K _ x
  refine ⟨EnrichedFunctor.ofDGMap H (fun {X Y} ↦ post X Y) ?_ ?_ ?_, fun _ ↦ rfl, ?_⟩
  · intro X Y n a
    refine DGFunctor.dgHom_ext K fun x ↦ ?_
    rw [DGFunctor.dgApp_dgDifferential, app, app]
    exact dgPostcomp_dgDifferential K (T.obj x) a
  · intro X
    refine DGFunctor.dgHom_ext K fun x ↦ ?_
    rw [DGFunctor.dgApp_dgId, app]
    exact dgPostcomp_dgId K (T.obj x) X
  · intro X Y Z i j n a b e
    refine DGFunctor.dgHom_ext K fun x ↦ ?_
    rw [DGFunctor.dgApp_dgComp, app, app, app]
    exact dgPostcomp_dgComp K (T.obj x) a b e
  · intro X Y n a x
    refine heq_of_eq (Eq.trans ?_ (app a x))
    apply congrArg (DGFunctor.dgApp K (F := H X) (G := H Y) n x)
    exact EnrichedFunctor.dgMap_ofDGMap H (fun {X Y} ↦ post X Y) _ _ _ n a

end WantedExt.AlgebraicGeometry.SolidFrobeniusComparison
