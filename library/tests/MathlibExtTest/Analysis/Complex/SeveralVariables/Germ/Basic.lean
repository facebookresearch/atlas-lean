/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.SeveralVariables.Germ.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public section

open Filter Topology

namespace MathlibExtTest.SeveralComplexVariables

open MathlibExt.SeveralComplexVariables holomorphicGerms

private theorem analyticAt_coord : AnalyticAt ℂ (fun z : Fin 2 → ℂ => z 0) 0 :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).analyticAt 0

/-! The germ of `exp z₀` at the origin of `ℂ²` is a unit, while the germ of the coordinate `z₀`
lies in the maximal ideal. -/

example : IsUnit (ofAnalyticAt (fun z : Fin 2 → ℂ => Complex.exp (z 0)) analyticAt_coord.cexp) := by
  rw [isUnit_iff_evalAtZero_ne_zero, evalAtZero_ofAnalyticAt]
  exact Complex.exp_ne_zero _

example : ofAnalyticAt (fun z : Fin 2 → ℂ => z 0) analyticAt_coord ∈
    IsLocalRing.maximalIdeal (holomorphicGerms 2) := by
  rw [maximalIdeal_eq_ker_evalAtZero, RingHom.mem_ker, evalAtZero_ofAnalyticAt]
  rfl

/-! The ring of germs is a local integral domain. -/

example (n : ℕ) : IsLocalRing (holomorphicGerms n) := inferInstance

example (n : ℕ) : IsDomain (holomorphicGerms n) := inferInstance

/-! Two functions analytic at the origin with the same Taylor coefficients agree near the
origin. -/

example {n : ℕ} {f g : (Fin n → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (h : ∀ m, taylorCoeff f m = taylorCoeff g m) : f =ᶠ[𝓝 0] g := by
  rw [← Filter.Germ.coe_eq, ← coe_ofAnalyticAt f hf, ← coe_ofAnalyticAt g hg, Subtype.coe_inj]
  apply taylorMap_injective
  rw [taylorMap_ofAnalyticAt, taylorMap_ofAnalyticAt]
  exact funext h

/-! The Taylor map is a ring homomorphism: on germs of analytic functions it sends products to
products of Taylor series, and constants to constants. -/

example {n : ℕ} {f g : (Fin n → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorSeries (f * g) = taylorSeries f * taylorSeries g :=
  taylorSeries_mul hf hg

example {n : ℕ} (c : ℂ) :
    taylorMap (ofAnalyticAt (fun _ : Fin n → ℂ => c) analyticAt_const) = MvPowerSeries.C c := by
  rw [taylorMap_ofAnalyticAt, taylorSeries_const]

/-! The constant coefficient of the Taylor series is the value at the origin. -/

example {n : ℕ} (g : holomorphicGerms n) :
    MvPowerSeries.constantCoeff (taylorMap g) = evalAtZero g :=
  constantCoeff_taylorMap g

end MathlibExtTest.SeveralComplexVariables
