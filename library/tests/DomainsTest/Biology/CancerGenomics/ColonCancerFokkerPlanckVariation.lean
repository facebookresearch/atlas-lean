/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.CancerGenomics.ColonCancerFokkerPlanckVariation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-! # Checks for anisotropic flux, both dose terms, and the temporal weak balance -/

namespace Domains.Biology.CancerGenomics.ColonCancerFokkerPlanck

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder)
open scoped BigOperators

private def fixture : Params where
  a := 0
  b := 0
  c := 0
  d := 0
  s := 1
  l := 1
  e := 0
  f := 0
  p := 0
  m := 0
  j := 0
  k := 1
  q := 0
  r₁ := 0
  r₂ := 0
  α := 0
  β := 0
  α₁ := 1
  α₂ := 2
  α₃ := 3
  α₄ := 4
  β₂ := 6
  β₃ := 7

private noncomputable def x : E 4 := WithLp.toLp 2 ![2, 3, 5, 7]

private noncomputable def sumCoords : E 4 →L[ℝ] ℝ := ∑ j : Fin 4, EuclideanSpace.proj j

private theorem partialDeriv_sumCoords (j : Fin 4) (y : E 4) :
    partialDeriv j sumCoords y = 1 := by
  classical
  simp [partialDeriv, sumCoords, ContinuousLinearMap.fderiv, PiLp.single_apply]

-- Both dose fields contribute. The directional drift sums to 57 and is multiplied by the
-- density. The same spatial factor also gives the mixed density/dose coefficient.
example : doseResidualIntegrand fixture (fun _ => ![2, 3]) (fun _ _ => 3)
      (fun _ => sumCoords) 0 x = -171 ∧
    doseResidualIntegrand fixture (fun _ => ![2, 3]) (fun _ _ => 2)
      (fun _ => sumCoords) 0 x = -114 := by
  simp only [doseResidualIntegrand, partialDeriv_sumCoords, mul_one, doseDrift,
    drift_sub_drift_zero]
  norm_num [Fin.sum_univ_four, fixture, x]

-- All four unequal dispersions contribute, with the factor 1/2 and no isotropy assumption.
example : fluxPairing fixture ![1, 2, 3, 4] (fun _ => ![2, 3]) (fun _ _ => 0)
    (fun _ _ _ => 1) (fun _ => sumCoords) 0 x = 15 := by
  simp only [fluxPairing, partialDeriv_sumCoords, mul_zero, sub_zero, mul_one]
  norm_num [Fin.sum_univ_four]

-- Independent check of the backward pairing: at α=0 the actual advection of the multiplier
-- has no factor of 9 from the base density, while the four diffusion terms give 15.
example : adjointWeakIntegrand fixture ![1, 2, 3, 4] 0 (fun _ => ![2, 3])
    (fun _ _ => 0) (fun _ _ => 9) (fun _ => sumCoords) (fun _ _ => 1)
    (fun _ _ _ => 1) (fun _ _ _ => 1) 0 x = -42 := by
  simp only [adjointWeakIntegrand, deriv_const, mul_zero, zero_mul, add_zero, zero_add]
  norm_num [Fin.sum_univ_four, drift, fixture, x, killRate]

-- Vary both doses with unequal weights. The spatial term vanishes on the empty domain, but
-- the exact scalar derivative is the nonzero sum 2 (5 * 2 * 4 + 7 * 3 * (-1)).
example : HasDerivAt (fun ε : ℝ =>
    lagrangian fixture ![1, 2, 3, 4] ∅ 2 3 5 7 0 0 0 0
      (fun _ => ![2 + ε * 4, 3 - ε]) 0) 38 0 := by
  let U : ℝ → Fin 2 → ℝ := fun _ => ![2, 3]
  let V : ℝ → Fin 2 → ℝ := fun _ => ![4, -1]
  have hU (i : Fin 2) : MemLp (fun t => U t i) 2 (volume.restrict (Ioo 0 2)) := memLp_const _
  have hV (i : Fin 2) : MemLp (fun t => V t i) 2 (volume.restrict (Ioo 0 2)) := memLp_const _
  have hR : ResidualIntegrable fixture ![1, 2, 3, 4] ∅ 2 U V 0 0 0 0 0 := by
    constructor <;> simp [cylinder]
  have he := hasDerivAt_lagrangianLine fixture ![1, 2, 3, 4] ∅ 2 3 5 7 0 0 0 0 0 0 0
    U V (by rw [sub_self]; exact MemLp.zero) MemLp.zero hU hV hR
  have hline (ε : ℝ) : U + ε • V = fun _ => ![2 + ε * 4, 3 - ε] := by
    funext t i
    fin_cases i <;> simp [U, V]
    ring
  norm_num [hline, trackingVariation, cylinder, U, V, measureReal_def, Real.volume_Ioo] at he
  exact he

-- A nonzero tested mass m(t)=2−t, constant flux 1 and θ(t)=1−t give the exact
-- initial trace contribution 2. This checks the signs in the integration-by-parts bridge.
example : (∫ t in Ioo (0 : ℝ) 1, ((2 - t) + (1 - t))) = 2 := by
  have hG : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 1) := by
    exact integrable_const _
  have hθ : ContDiff ℝ 1 (fun t : ℝ => 1 - t) := contDiff_const.sub contDiff_id
  have h := integrate_balance (Tf := 1) (m₀ := 2) (m := fun t => 2 - t)
    (θ := fun t => 1 - t) (by norm_num) hG hθ (by norm_num) (by
      intro t ht
      simp [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal ht.1])
  simpa [deriv_const_sub_id] using h

end Domains.Biology.CancerGenomics.ColonCancerFokkerPlanck
