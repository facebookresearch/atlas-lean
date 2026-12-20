/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.TotalRightDerivedTriangulated
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusSingle
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusUnboundedComparison
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle

/-!
# Ordinary dimension shifting through an injective middle object

A short exact coefficient sequence `0 → A → I → B → 0` with `I` injective
has an invertible connecting map `RᵖF(B) → Rᵖ⁺¹F(A)` for `p>0`. The map is
constructed from the cohomology connecting map of the canonical mapped single
triangle, with the total-derived single comparisons at its endpoints.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Functor

open Limits

universe uC uD vC vD wC wD w

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
  [Abelian C] [Abelian D] [EnoughInjectives C] [IsGrothendieckAbelian.{w} C]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

local notation "RF" =>
  (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
    DerivedCategory.Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))

/-- Canonical total cohomology of a single object, using the existing
bounded-to-total and ordinary single comparisons locally. -/
def totalSingleHomologyComparison (p : ℕ) :
    DerivedCategory.singleFunctor C 0 ⋙ RF ⋙ DerivedCategory.homologyFunctor D (p : ℤ) ≅
      F.rightDerived p :=
  Functor.isoWhiskerLeft (DerivedCategory.Plus.singleFunctor C 0)
    (F.rightDerivedFunctorPlusUnboundedHomologyIso
      (CochainComplex.exists_quasiIso_isKInjective_of_isGrothendieckAbelian (C := C)) RF
      ((F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
        DerivedCategory.Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))) (p : ℤ)).symm ≪≫
    F.rightDerivedFunctorPlusSingleIso p

/-- Degree-zero coefficient comparison from the same canonical constructors. -/
def totalSingleZeroCoefficientComparison :
    DerivedCategory.singleFunctor C 0 ⋙ RF ⋙ DerivedCategory.homologyFunctor D 0 ≅ F :=
  F.totalSingleHomologyComparison 0 ≪≫ F.rightDerivedZeroIsoSelf

/-- The ordinary connecting map is the total-cohomology connecting
map read through the two canonical single-object comparisons. -/
def injectiveMiddleDimensionShift (S : ShortComplex C) (hS : S.ShortExact) (p : ℕ) :
    (F.rightDerived p).obj S.X₃ ⟶ (F.rightDerived (p+1)).obj S.X₁ :=
  (F.totalSingleHomologyComparison p).inv.app S.X₃ ≫
    DerivedCategory.HomologySequence.δ (RF.mapTriangle.obj hS.singleTriangle)
      (p : ℤ) ((p+1 : ℕ) : ℤ) (by omega) ≫
        (F.totalSingleHomologyComparison (p+1)).hom.app S.X₁

/-- Injectivity of the middle coefficient object makes the positive
connecting map invertible by the long exact cohomology sequence. -/
theorem isIso_injectiveMiddleDimensionShift (S : ShortComplex C) (hS : S.ShortExact)
    [Injective S.X₂] (p : ℕ) (hp : 0 < p) :
    IsIso (F.injectiveMiddleDimensionShift S hS p) := by
  letI := F.totalRightDerived_isTriangulated_of_isGrothendieckAbelian
  let T := RF.mapTriangle.obj hS.singleTriangle
  have hT : T ∈ distTriang (DerivedCategory D) :=
    RF.map_distinguished hS.singleTriangle hS.singleTriangle_distinguished
  have hzero : IsZero ((F.rightDerived p).obj S.X₂) := by
    cases p with
    | zero => omega
    | succ n => exact F.isZero_rightDerived_obj_injective_succ n S.X₂
  have hz : IsZero ((DerivedCategory.homologyFunctor D (p : ℤ)).obj T.obj₂) :=
    hzero.of_iso ((F.totalSingleHomologyComparison p).app S.X₂)
  have hz₁ : IsZero ((DerivedCategory.homologyFunctor D ((p+1 : ℕ) : ℤ)).obj T.obj₂) :=
    (F.isZero_rightDerived_obj_injective_succ p S.X₂).of_iso
      ((F.totalSingleHomologyComparison (p+1)).app S.X₂)
  have hm :=
    (DerivedCategory.HomologySequence.exact₃ T hT (p : ℤ) ((p+1 : ℕ) : ℤ) (by omega)).mono_g_iff
  have he :=
    (DerivedCategory.HomologySequence.exact₁ T hT (p : ℤ) ((p+1 : ℕ) : ℤ) (by omega)).epi_f_iff
  letI hmono := hm.2 (hz.eq_of_src _ _)
  letI hepi := he.2 (hz₁.eq_of_tgt _ _)
  letI hδ : IsIso (DerivedCategory.HomologySequence.δ T
      (p : ℤ) ((p+1 : ℕ) : ℤ) (by omega)) := isIso_of_mono_of_epi _
  dsimp only [injectiveMiddleDimensionShift]
  infer_instance

/-- Vanishing of the next ordinary-derived coefficient object transfers
back through the earned connecting isomorphism. -/
theorem isZero_rightDerived_of_injectiveMiddle_next (S : ShortComplex C)
    (hS : S.ShortExact) [Injective S.X₂] (p : ℕ) (hp : 0 < p)
    (hnext : IsZero ((F.rightDerived (p+1)).obj S.X₁)) :
    IsZero ((F.rightDerived p).obj S.X₃) := by
  letI := F.isIso_injectiveMiddleDimensionShift S hS p hp
  exact hnext.of_iso (asIso (F.injectiveMiddleDimensionShift S hS p))

/-- The first connecting comparison identifies the cokernel of the
mapped coefficient epimorphism with the first derived source object. -/
def injectiveMiddleCokernelIso (S : ShortComplex C) (hS : S.ShortExact)
    [Injective S.X₂] : cokernel (F.map S.g) ≅ (F.rightDerived 1).obj S.X₁ := by
  letI := F.totalRightDerived_isTriangulated_of_isGrothendieckAbelian
  let T := RF.mapTriangle.obj hS.singleTriangle
  have hT : T ∈ distTriang (DerivedCategory D) :=
    RF.map_distinguished hS.singleTriangle hS.singleTriangle_distinguished
  let e₂ := (F.totalSingleZeroCoefficientComparison).app S.X₂
  let e₃ := (F.totalSingleZeroCoefficientComparison).app S.X₃
  let e₁ := (F.totalSingleHomologyComparison 1).app S.X₁
  let f := (DerivedCategory.homologyFunctor D 0).map T.mor₂
  let δ := DerivedCategory.HomologySequence.δ T 0 1 rfl
  have hz : IsZero ((DerivedCategory.homologyFunctor D 1).obj T.obj₂) :=
    (F.isZero_rightDerived_obj_injective_succ 0 S.X₂).of_iso
      ((F.totalSingleHomologyComparison 1).app S.X₂)
  have hδ : Epi δ :=
    ((DerivedCategory.HomologySequence.exact₁ T hT 0 1 rfl).epi_f_iff).2
      (hz.eq_of_tgt _ _)
  letI := hδ
  have hexact := DerivedCategory.HomologySequence.exact₃ T hT 0 1 rfl
  let k : cokernel f ≅ (DerivedCategory.homologyFunctor D 1).obj T.obj₁ :=
    (cokernelIsCokernel f).coconePointUniqueUpToIso hexact.gIsCokernel
  have w : f ≫ e₃.hom = e₂.hom ≫ F.map S.g := by
    simpa only [Functor.comp_map] using (F.totalSingleZeroCoefficientComparison).hom.naturality S.g
  let c : cokernel f ≅ cokernel (F.map S.g) :=
    cokernel.mapIso f (F.map S.g) e₂ e₃ w
  exact c.symm ≪≫ k ≪≫ e₁

end CategoryTheory.Functor
