/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationDynamics.AgeStructuredPatchThreshold
import MathlibExt.LinearAlgebra.Matrix.SpectralRadiusBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory Set AgeStructuredPatch

example (B : ℝ) (Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ) :
    nextGeneration B (fun _ _ => 0) Y = 0 := by
  ext i j; simp [nextGeneration]

example (B : ℝ) (m : ℝ → Fin 2 → ℝ) (i j : Fin 2) (hij : i ≠ j) :
    nextGeneration B m (fun _ => 1) i j = 0 := by
  simp [nextGeneration, hij]

open Real Filter
open scoped Topology

-- A nonzero renewal solution on the unit age window, tested exactly at the time cutoff:
-- n(a,t) = exp(a-t), m(a) = exp(-a), Y(a) = 1 and ρ(t) = exp(-t).
example : IntegrableOn (fun a : ℝ => exp (a - 1)) (Ioo 0 1) ∧
    IntegrableOn (fun a : ℝ => exp (-a) * exp (a - 1)) (Ioo 0 1) := by
  let m (a : ℝ) (_ : Unit) := exp (-a)
  let Y (_ : ℝ) : Matrix Unit Unit ℝ := fun _ _ => 1
  let K := nextGeneration 1 m Y
  let k := ∫ a : ℝ in Ioo 0 1, exp (-a)
  have hK (i j : Unit) : K i j = k := by simp [K, nextGeneration, m, Y, k]
  have hk : k < 1 := by
    have H := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (f := fun a : ℝ => exp (-a)) (g := fun _ => 1) zero_lt_one (by fun_prop) continuousOn_const
      (fun a ha => exp_le_one_iff.mpr (neg_nonpos.mpr ha.1.le))
      ⟨1, ⟨zero_le_one, le_rfl⟩, exp_lt_one_iff.mpr (by norm_num)⟩
    simpa [k, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] using H
  have hR : spectralRadius ℂ (K.map Complex.ofReal) < 1 := by
    have hnn (i j : Unit) : 0 ≤ K i j := by rw [hK]; exact integral_nonneg fun _ => (exp_pos _).le
    apply (Matrix.spectralRadius_le_ofReal_sup'_rowSum hnn).trans_lt
    simpa [hK] using (ENNReal.ofReal_lt_one.mpr hk)
  have hcont : Continuous (fun a : ℝ => exp (-a)) := by fun_prop
  have H := finite_lifespan_extinction (ι := Unit) zero_lt_one m Y
    (fun a _ _ => (exp_pos _).le) (fun _ _ _ _ => zero_le_one)
    (fun _ _ => continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (fun _ _ => by simpa [m, Y] using hcont.integrableOn_Icc.mono_set (Ioo_subset_Icc_self
      (a := (0 : ℝ)) (b := 1))) (fun a t _ => exp (a - t)) (fun t _ => exp (-t))
    (fun _ _ _ _ _ => (exp_pos _).le) (fun _ => hcont.aestronglyMeasurable)
    (fun t _ _ => (show Continuous (fun a : ℝ => exp (a - t)) by fun_prop).aestronglyMeasurable)
    (by
      intro t _ _
      simp [m, ← exp_add, show ∀ a : ℝ, -a + (a - t) = -t by intro a; ring])
    ⟨fun _ => 1, fun t ht _ => exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩ (by
      intro t _ a _ i; simp [Y, Matrix.mulVec, dotProduct, neg_sub]) hR
  exact (H ()).1 1 le_rfl
