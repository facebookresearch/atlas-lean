/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.MixedRectangularIncrement
import Mathlib.Analysis.Calculus.Deriv.Pow

open MixedRectangularIncrement Set Filter
open scoped Topology

-- Oppositely directed steps in the same coordinate produce the expected mixed derivative.
example : ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1,
    fderiv ℝ (fun q : ℝ => fderiv ℝ (fun z : ℝ => z ^ 2) q 1) (s * 2 + t * (-3)) 1 = 2 := by
  obtain ⟨s, hs, t, ht, H⟩ := exists_mixed_increment_point (x := (0 : ℝ)) (f := fun z => z ^ 2)
    isOpen_univ (by fun_prop) 1 1 2 (-3) (by simp)
  refine ⟨s, hs, t, ht, ?_⟩
  simp only [smul_eq_mul, mul_one, zero_add] at H
  linear_combination H / 6

-- Approach the two-parameter limit along (t²,−t): both signs and unrelated rates are permitted.
private abbrev nz := {d : ℝ × ℝ | d.1 * d.2 ≠ 0}
private theorem small_steps : Tendsto (fun t : ℝ => (t ^ 2, -t)) (𝓝[≠] 0) (𝓝[nz] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : Continuous (fun t : ℝ => (t ^ 2, -t)) := by fun_prop
    have h := (hc.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    simpa only [zero_pow (by decide : 2 ≠ 0), neg_zero, Prod.zero_eq_mk] using h
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero (pow_ne_zero _ ht) (neg_ne_zero.mpr ht)

example : Tendsto (fun t : ℝ => ((t ^ 2 - t) ^ 2 - (t ^ 2) ^ 2 - (-t) ^ 2) / (t ^ 2 * -t))
    (𝓝[≠] 0) (𝓝 (2 : ℝ)) := by
  have h := (tendsto_mixed_increment (x := (0 : ℝ)) (f := fun z => z ^ 2) isOpen_univ
    (by fun_prop) (mem_univ _) 1 1).comp small_steps
  have hf (x : ℝ) : fderiv ℝ (fun z : ℝ => z ^ 2) x 1 = 2 * x := by
    simp
  have hd : fderiv ℝ (fun x : ℝ => 2 * x) 0 1 = 2 := by
    simp
  simpa [Function.comp_def, hf, hd, smul_eq_mul, sub_eq_add_neg] using h

-- Evaluate both the ordinary mixed partial and a repeated-index partial of a coordinate product.
private abbrev e (i : Fin 2) : Fin 2 → ℝ := Pi.single i 1

private theorem mixed (i j : Fin 2) :
    lineDeriv ℝ (fun q => lineDeriv ℝ (fun z : Fin 2 → ℝ => z 0 * z 1) q (Pi.single i 1))
      0 (Pi.single j 1) = e i 0 * e j 1 + e i 1 * e j 0 := by
  let f := fun z : Fin 2 → ℝ => z 0 * z 1
  have h := (tendsto_coordinate_quotient (x := 0) (f := f) isOpen_univ
    (by dsimp [f]; fun_prop) (mem_univ _) i j).comp small_steps
  apply tendsto_nhds_unique h
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  dsimp [Function.comp_def, f, Pi.smul_apply, smul_eq_mul]
  field_simp; ring

example : lineDeriv ℝ (fun q => lineDeriv ℝ (fun z : Fin 2 → ℝ => z 0 * z 1) q (Pi.single 0 1))
    0 (Pi.single 1 1) = 1 ∧
    lineDeriv ℝ (fun q => lineDeriv ℝ (fun z : Fin 2 → ℝ => z 0 * z 1) q (Pi.single 0 1))
      0 (Pi.single 0 1) = 0 := by
  exact ⟨by simpa [e, Pi.single_apply] using mixed 0 1,
    by simpa [e, Pi.single_apply] using mixed 0 0⟩
