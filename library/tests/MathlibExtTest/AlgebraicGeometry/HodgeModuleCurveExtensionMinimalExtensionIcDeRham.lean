/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.HodgeModuleCurveExtensionMinimalExtensionIcDeRham
import Mathlib.Algebra.Homology.SingleHomology

/-!
# Horizontal sections and primitives in the minimal extension

The connection maps the minimal extension onto itself, and each horizontal section of the
minimal extension is the constant Laurent series of a vector killed by the logarithm.
-/

noncomputable section

open CategoryTheory
open MathlibExt.Geometry.RationalHodgeStructures
open MathlibExt.Geometry.LimitingHodgeStructures
open MathlibExt.AlgebraicGeometry.HodgeModuleCurveExtension
open WantedExt.AlgebraicGeometry.HodgeModuleCurveExtensionWanted

namespace MathlibExtTest.AlgebraicGeometry.HodgeModuleCurveExtensionMinimalExtensionIcDeRham

example (V : ModuleCat.{0} ℚ) [FiniteDimensional ℚ V]
    (C : RationalComplexification V) (r : ℕ)
    (e : C.complexSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin r)) (w : ℤ)
    (H : PolarizedPeriodVariation C e w) (b : ℕ) (hb : 0 < b)
    (hT : (H.rationalDeck.toLinearMap - 1) ^ b = 0)
    (u : Fin r → LocalMeromorphicSeries) (hu : u ∈ minimalModule C e H b) :
    ∃ v ∈ minimalModule C e H b, formalConnection C e H b v = u := by
  obtain ⟨η, hη, -⟩ := minimal_extension_ic_deRham V C r e w H b hb hT
  have h1 : (minimalDeRhamComplex C e H b).ExactAt 1 :=
    (exactAt_iff_of_quasiIsoAt η 1).mp
      (HomologicalComplex.exactAt_single_obj _ _ _ _ one_ne_zero)
  rw [HomologicalComplex.exactAt_iff' _ 0 1 2 (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at h1
  obtain ⟨v, hv⟩ := h1 ⟨u, hu⟩
    ((ModuleCat.isZero_iff_subsingleton.mp (Limits.isZero_zero (ModuleCat.{0} ℂ))).elim _ _)
  exact ⟨v.1, v.2, congrArg Subtype.val hv⟩

example (V : ModuleCat.{0} ℚ) [FiniteDimensional ℚ V]
    (C : RationalComplexification V) (r : ℕ)
    (e : C.complexSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin r)) (w : ℤ)
    (H : PolarizedPeriodVariation C e w) (b : ℕ) (hb : 0 < b)
    (hT : (H.rationalDeck.toLinearMap - 1) ^ b = 0)
    (x : Fin r → LocalMeromorphicSeries) (hx : x ∈ minimalModule C e H b)
    (h : formalConnection C e H b x = 0) :
    ∃ v ∈ LinearMap.ker (truncatedComplexLog C e H b),
      ∀ i, x i = algebraMap ℂ LocalMeromorphicSeries (e v i) := by
  obtain ⟨η, hη, hnorm⟩ := minimal_extension_ic_deRham V C r e w H b hb hT
  let A := ModuleCat.of ℂ (LinearMap.ker (truncatedComplexLog C e H b))
  have h0 := (quasiIsoAt_iff' η 0 0 1 CochainComplex.prev_nat_zero (by simp)).mp
    (hη.quasiIsoAt 0)
  rw [ShortComplex.quasiIso_iff_of_zeros, ShortComplex.moduleCat_exact_iff] at h0
  rotate_left
  · change ((HomologicalComplex.single _ (ComplexShape.up ℕ) 0).obj A).d 0 0 = 0
    exact HomologicalComplex.shape _ 0 0 (by simp)
  · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0 A 1
      one_ne_zero).eq_of_tgt _ _
  · change (minimalDeRhamComplex C e H b).d 0 0 = 0
    exact HomologicalComplex.shape _ 0 0 (by simp)
  obtain ⟨a, ha⟩ := h0.1 ⟨x, hx⟩ (Subtype.ext h)
  let v := (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 A).hom a
  refine ⟨v.1, v.2, fun i ↦ ?_⟩
  rw [← hnorm v i, ConcreteCategory.comp_apply, Iso.hom_inv_id_apply]
  exact congrFun (congrArg Subtype.val ha.symm) i

end MathlibExtTest.AlgebraicGeometry.HodgeModuleCurveExtensionMinimalExtensionIcDeRham
