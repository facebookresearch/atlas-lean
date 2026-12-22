/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.HodgeModuleCurveExtensionMinimalExtensionGoodHodgeFiltration

/-!
# Iterated connections in the good Hodge filtration

Every section of the minimal extension lies in a step from which its successive
connection images increase the filtration index by at most one per iteration.
-/

noncomputable section

open CategoryTheory
open MathlibExt.Geometry.RationalHodgeStructures
open MathlibExt.Geometry.LimitingHodgeStructures
open MathlibExt.AlgebraicGeometry.HodgeModuleCurveExtension
open WantedExt.AlgebraicGeometry.HodgeModuleCurveExtensionWanted

namespace MathlibExtTest.AlgebraicGeometry.HodgeModuleCurveExtension

example (V : ModuleCat.{0} ℚ) [FiniteDimensional ℚ V]
    (C : RationalComplexification V) (r : ℕ)
    (e : C.complexSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin r)) (w : ℤ)
    (H : PolarizedPeriodVariation C e w) (b : ℕ) (hb : 0 < b)
    (hT : (H.rationalDeck.toLinearMap - 1) ^ b = 0)
    (E : PeriodExtension C e H b) (v : Fin r → LocalMeromorphicSeries)
    (hv : v ∈ minimalModule C e H b) :
    ∃ p : ℤ, ∀ n : ℕ, (formalConnection C e H b)^[n] v ∈ hodgeFiltration C e H b E (p + n) := by
  have good := minimal_extension_good_hodge_filtration V C r e w H b hb hT E
  rw [← good.exhaustive, Submodule.mem_iSup_of_directed _ good.monotone.directed_le] at hv
  obtain ⟨p, hp⟩ := hv
  refine ⟨p, fun n ↦ ?_⟩
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, Function.iterate_succ_apply']
    exact good.differential _ (Submodule.subset_span ⟨_, ih, rfl⟩)

end MathlibExtTest.AlgebraicGeometry.HodgeModuleCurveExtension
