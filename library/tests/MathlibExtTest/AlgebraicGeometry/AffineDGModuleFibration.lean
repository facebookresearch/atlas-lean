/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.AffineDGModuleFibration

/-!
# The native edge of affine scalar extension

For every input vertex, the transport over a whole interval gives a cocartesian edge
over the specified algebra arrow. Its target is the realization of the extended module.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.NativeDGNerveModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicTopology.CategoricalCocartesianSections
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open scoped Simplicial

universe u

variable {k : Type u} [CommRing k] (N : ShuffleAlgebraFunctor k)
    (S : AffineScalarSystem N) {A B : SAlg k} (f : A ⟶ B)

local notation "M" => affine_dg_module_fibration k N S
local notation "D" A => dgNerve (k := k) (DGDerivedModules k (coefficientCategory N A))

example (a : (D A) _⦋0⦌) :
    ∃ e : (M).total _⦋1⦌,
      (M).projection.app (op ⦋1⦌) e = ComposableArrows.mk₁ f ∧
      IsCocartesianEdge (M).projection e ∧
      (M).total.δ 0 e =
        ((M).realization B ≫ pullback.fst _ _).app (op ⦋0⦌)
          ((dgNerveMap (S.extension A B f).functor).app (op ⦋0⦌) a) := by
  let t := SSet.stdSimplex.edge.{u + 1} 1 0 1 (by decide)
  let p : ((D A) ⊗ (Δ[1] : SSet.{u + 1})).obj (op ⦋1⦌) := ((D A).σ 0 a, t)
  refine ⟨((M).transport A B f).app _ p, ?_,
    (M).transport_cocartesian A B f a, ?_⟩
  · refine ((M).transport_base A B f _ ((D A).σ 0 a) t).trans ?_
    erw [SSet.yonedaEquiv_symm_app]
    exact ComposableArrows.ext₁ rfl rfl (by simp; rfl)
  have h := ((M).transport A B f).naturality_apply (SimplexCategory.δ (0 : Fin 2)).op p
  refine h.symm.trans ?_
  have ha : (D A).δ 0 ((D A).σ 0 a) = a := by
    exact (D A).δ_comp_σ_self_apply 0 a
  have ht := ConcreteCategory.congr_hom
    (NatTrans.congr_app ((M).transport_target A B f) (op ⦋0⦌)) a
  refine Eq.trans ?_ ht
  apply congrArg (((M).transport A B f).app (op ⦋0⦌))
  refine Prod.ext ha ?_
  apply SSet.stdSimplex.ext
  intro i
  fin_cases i
  rfl
