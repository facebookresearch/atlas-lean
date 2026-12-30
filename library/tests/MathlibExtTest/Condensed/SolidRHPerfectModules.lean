/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Condensed.SolidRHPerfectModules

/-! # The local Riemann--Hilbert functor on the free module and on its retracts -/

open CategoryTheory MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open MathlibExt.DGPerfectExtension
open MathlibExt.AlgebraicGeometry.AffineUntiltingGeometry
open MathlibExt.Condensed
open LocalSolidCoefficientModels SolidTorsionFrobeniusModels SolidWeakPerfectModels
open FrobeniusModuleHomModels FrobeniusCoefficientUnit SolidFpScalarModels
open SolidOverconvergentRHModels
open WantedExt.AlgebraicGeometry.SolidFrobeniusComparison

variable (p : ℕ) [Fact p.Prime] (P : AffineUntilting p)
  (π : Pseudouniformizer p P) (h : π.element ∣ (p : P.pair.plus))
  (M : TorsionModel p P π) (F : FrobeniusModel p P π h M)
  (E : Enhancement p P π h M F) (U : UnitInductionModel p P π M)
  (A : CompactUnit p P π h M F U) (V : AlmostUnit p P π h M F U A)
  (S : FpScalarModel p P π) (B : UnitFunctor p P π h M F E U A V S)
  (R : UnitHomFunctor p P π h M F B) (L : RHPModel p P π h M F B R)

-- The hypothesis on a source object is satisfied by the module of every finite cell.
example (hP : IsStrictlyTotallyDisconnected p P) (T : FiniteCellDG (SourceCoefficient p P)) :
    letI := E.category
    IsWeaklyAlmostPerfect p P π M U
      (L.functor.obj ⟨cellModule T, cell_cofibrant T⟩).module :=
  localRHPerfect p P π h M F E U A V S B R L hP ⟨cellModule T, cell_cofibrant T⟩
    ⟨T, 𝟙 _, 𝟙 _, Category.id_comp _⟩

-- Unfolded, the conclusion gives for each almost scalar a map to an almost perfect module.
example (hP : IsStrictlyTotallyDisconnected p P) (X : Source p P)
    (hX : IsPerfectModule (SourceCoefficient p P) X.obj) (a : TorsionRing p P π)
    (ha : a ∈ torsionAlmostIdeal p P π M.almost) :
    ∃ (T : DGDerivedModules (TorsionRing p P π) (discreteCoefficientCategory (TorsionRing p P π)))
      (Y : TorsionCategory p P π M) (e : (U.induce p P π M T).obj ⟶ Y.obj),
      IsPerfectModule (discreteCoefficientCategory (TorsionRing p P π)) T.obj ∧
        IsAlmostEquivalence p P π M e := by
  obtain ⟨T, hT, Y, e, he, _⟩ := localRHPerfect p P π h M F E U A V S B R L hP X hX a ha
  exact ⟨T, Y, e, hT, he⟩

#print axioms localRHPerfect
