/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.EarthScience.Kelvin
import Mathlib.Tactic.Ring

open Kelvin Real Set Filter Topology
open scoped ComplexConjugate

-- Index zero represents the first positive harmonic, not the constant mode.
example : wave (0 : Fin 1) (π / 2) = Complex.I ∧
    conj (wave (0 : Fin 1) (π / 2)) = -Complex.I := by
  have h : wave (0 : Fin 1) (π / 2) = Complex.I := by
    simpa [wave, mul_comm] using Complex.exp_pi_div_two_mul_I
  simp [h]

example (K : ℝ → ℝ → ℝ) (t : ℝ) :
    coeff K t (1 : Fin 2) = fourierCoeffOn Real.two_pi_pos (fun x => (K t x : ℂ)) 2 := by
  rfl

-- The jump at time zero lies outside the interval of smoothness.
private noncomputable def stepWave (t _x : ℝ) : ℝ := if 0 < t then 1 else 0

example (t : ℝ) (ht : 0 < t) :
    energy stepWave (fun _ : Fin 1 => fun _ => Complex.I) t = 3 * π := by
  have hs : ContDiffOn ℝ 1 (Function.uncurry stepWave) (Ioi 0 ×ˢ univ) :=
    contDiffOn_const.congr fun p hp => ite_eq_left (show 0 < p.1 from hp.1)
  have h := conservation (Ioi 0) isOpen_Ioi isPreconnected_Ioi (m := 1) le_rfl stepWave
    (fun _ _ => Complex.I) (fun _ => 0) hs (fun _ _ _ => rfl) (by
      intro s hs x
      have hd : HasDerivAt (fun u => stepWave u x) 0 s := by
        apply (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
        filter_upwards [Ioi_mem_nhds hs] with u hu using ite_eq_left hu
      rw [hd.deriv]
      simp [stepWave]) (by
      intro s _ j
      simpa using hasDerivAt_const s Complex.I)
  rw [h t ht 1 one_pos]
  simp [energy, stepWave, P, intervalIntegral.integral_const]
  ring
