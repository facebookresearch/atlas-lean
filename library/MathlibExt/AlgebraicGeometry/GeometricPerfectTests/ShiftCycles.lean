/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.ShiftFamilies

/-! # Closed maps to shifted right DG modules -/

public noncomputable section

open CategoryTheory MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open CochainComplex.HomComplex

namespace MathlibExt.CategoryTheory.DGModuleShifts

universe u
variable {k : Type u} [CommRing k] {C : DGCat k} (P B : RightModule k C)

private def shiftFamilies (s : ℤ) :
    (∀ x, Cochain (P.toEnrichedFunctor.obj x) (B.toEnrichedFunctor.obj x) s) ≃
      (∀ x, Cochain (P.toEnrichedFunctor.obj x)
        ((shiftModel B s).module.toEnrichedFunctor.obj x) 0) :=
  Equiv.piCongrRight fun x ↦ (Cochain.rightShiftAddEquiv _ (B.toEnrichedFunctor.obj x) s s 0
    (zero_add _)).toEquiv

private def shiftNaturalFamilies (s : ℤ) :
    P.natTransSubmodule B s ≃ P.natTransSubmodule (shiftModel B s).module 0 :=
  (shiftFamilies P B s).subtypeEquiv fun a ↦
    DGFunctor.mem_natTransSubmodule.trans <|
      (shift_family_natural_iff (P := P) (B := B) (s := s) (b := a)).symm.trans
        DGFunctor.mem_natTransSubmodule.symm

/-- Degree-`s` homogeneous module morphisms correspond to homogeneous degree-zero morphisms
into the shifted module. Neither side is required to be closed. -/
def shiftHomEquiv (s : ℤ) : DGHom k s P B ≃ DGHom k 0 P (shiftModel B s).module :=
  (DGFunctor.dgHomEquiv k P B s).toEquiv.trans ((shiftNaturalFamilies P B s).trans
    (DGFunctor.dgHomEquiv k P (shiftModel B s).module 0).symm.toEquiv)

/-- The shifted family is the ordinary right shift on each cochain component. -/
theorem shiftHomEquiv_app (s : ℤ) (a : DGHom k s P B) (x : Cᵒᵖ) :
    DGFunctor.dgApp k 0 x (shiftHomEquiv P B s a) =
      (DGFunctor.dgApp k s x a : Cochain _ _ s).rightShift s 0 (zero_add s) := by
  rw [DGFunctor.dgApp_apply k a x]
  exact DGFunctor.dgApp_dgHomEquiv_symm_apply k _ x

private theorem closed_iff_components {A N : RightModule k C} {n : ℤ} {a : DGHom k n A N} :
    dgDifferential k n a = 0 ↔
      ∀ x : Cᵒᵖ, δ n (n + 1) (DGFunctor.dgApp k n x a : Cochain _ _ n) = 0 := by
  constructor
  · intro h x
    rw [← dgDifferential_linearHomComplex, ← DGFunctor.dgApp_dgDifferential, h, map_zero]
  · intro h
    apply DGFunctor.dgHom_ext k
    intro x
    rw [DGFunctor.dgApp_dgDifferential, map_zero, dgDifferential_linearHomComplex, h]

/-- The shift of a homogeneous module morphism is closed precisely when the original morphism is. -/
theorem shiftHomEquiv_closed {P B : RightModule k C} {s : ℤ} {a : DGHom k s P B} :
    shiftHomEquiv P B s a ∈ dgCycles k P (shiftModel B s).module ↔ dgDifferential k s a = 0 := by
  rw [mem_dgCycles, closed_iff_components, closed_iff_components]
  apply forall_congr'
  intro x
  let v : Cochain (P.toEnrichedFunctor.obj x) (B.toEnrichedFunctor.obj x) s :=
    DGFunctor.dgApp k s x a
  rw [shiftHomEquiv_app]
  change δ 0 1 (v.rightShift s 0 (zero_add _)) = 0 ↔ δ s (s + 1) v = 0
  rw [Cochain.δ_rightShift v s 0 1 (zero_add s) (s + 1) (by omega)]
  constructor
  · intro e
    have h := congrArg (s.negOnePow • ·) e
    rw [smul_smul, Int.units_mul_self, one_smul, smul_zero] at h
    exact (Cochain.rightShiftAddEquiv _ _ (s + 1) s 1 (by omega)).map_eq_zero_iff.mp h
  · intro e
    rw [e, Cochain.rightShift_zero, smul_zero]

/-- Closed degree-`s` module morphisms are ordinary module maps to the actual shifted module. -/
def shiftCycleEquiv (s : ℤ) :
    {a : DGHom k s P B // dgDifferential k s a = 0} ≃ (P ⟶ (shiftModel B s).module) :=
  ((shiftHomEquiv P B s).subtypeEquiv
    (fun a ↦ (shiftHomEquiv_closed (P := P) (B := B) (a := a)).symm)).trans
    (DGFunctor.homEquivDGCycles k _ _).symm

/-- Evaluation of the ordinary map associated to a closed homogeneous family recovers the
original component from degree `i` to `i + s`. -/
theorem shiftCycleEquiv_f (s : ℤ) (a : {v : DGHom k s P B // dgDifferential k s v = 0})
    (x : Cᵒᵖ) (i : ℤ) :
    (moduleComponent (shiftCycleEquiv P B s a) x).f i =
      (DGFunctor.dgApp k s x a.1 : Cochain _ _ s).v i (i + s) rfl := by
  let z : dgCycles k P (shiftModel B s).module := ⟨shiftHomEquiv P B s a.1,
    (shiftHomEquiv_closed (P := P) (B := B) (a := a.1)).2 a.2⟩
  change (((DGFunctor.homEquivDGCycles k _ _).symm z).dgApp x : Cochain _ _ 0).v i i _ = _
  rw [DGNatTrans.dgApp_eq_dgClosedHom, ← DGFunctor.dgApp_homEquivDGCycles_apply,
    Equiv.apply_symm_apply]
  let get (f : Cochain (P.toEnrichedFunctor.obj x) ((B.toEnrichedFunctor.obj x)⟦s⟧) 0) :=
    f.v i i (add_zero i)
  refine (congrArg get (shiftHomEquiv_app P B s a.1 x)).trans ?_
  simp [get, Cochain.rightShift_v _ s 0 (zero_add s) i i (add_zero _) (i + s) rfl,
    CochainComplex.shiftFunctorObjXIso]

end MathlibExt.CategoryTheory.DGModuleShifts
