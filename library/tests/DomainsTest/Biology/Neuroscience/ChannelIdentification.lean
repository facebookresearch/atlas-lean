/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.ChannelIdentification

/-! # Checks for channel identification with period four -/

open ChannelIdentification MeasureTheory
open scoped ComplexConjugate

example (t : ℝ) : mode 4 (-1) t = conj (mode 4 1 t) := by
  rw [mode, mode, fourier_neg, map_div₀, Complex.conj_ofReal]

private lemma sqrt_four : Real.sqrt 4 = 2 := by
  have h := Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)
  norm_num at h
  exact h

-- Period four distinguishes the normalised constant mode from the unit character.
private lemma unit_input : signal 4 1 (Pi.single 0 2) = fun _ ↦ 1 := by
  funext t
  norm_num [signal, Pi.single_apply, mode, sqrt_four, ite_mul]

private lemma hperiod : (4 : ℝ) = 2 * Real.pi * (1 : ℕ) / (Real.pi / 2) := by
  have := Real.pi_pos
  field_simp
  ring

example : project 4 1 (fun _ ↦ 1) = fun _ ↦ 1 := by
  have h := conditionalDuality 1 (Real.pi / 2) 4 one_pos (by positivity) hperiod
    (Pi.single 0 2) (fun _ ↦ 0) (integrable_zero _ _ _) (by simp)
  simpa only [unit_input] using h.1

-- A single DC coefficient senses the whole period, not its probability average.
example (t : ℝ) : project 4 0 (fun _ ↦ (3 : ℂ)) t = 3 := by
  norm_num [project, mode, sqrt_four, map_ofNat]

-- A box filter and a constant unit input produce drive four. From 0 to 1 the spike
-- constraint with capacitance five and unit threshold and bias gives q = 4.
example :
    let h := (Set.Icc (0 : ℝ) 4).indicator (fun _ ↦ (1 : ℂ))
    let c : ℤ → ℂ := Pi.single 0 2
    let φ := signal 4 1 (fun l ↦ Real.sqrt 4 * ∫ t in (0 : ℝ)..1, conj (c l) * conj (mode 4 l t))
    (4 : ℂ) = ∫ s in (0 : ℝ)..4, project 4 1 h s * conj (φ s) := by
  intro h c φ
  have hi : Integrable h := (integrable_indicator_iff measurableSet_Icc).mpr
    (continuous_const.integrableOn_Icc)
  have hs : Function.support h ⊆ Set.Icc 0 4 := Set.support_indicator_subset
  let t : Fin 2 → Set.Icc (0 : ℝ) 4 := ![⟨0, by norm_num⟩, ⟨1, by norm_num⟩]
  have ht : StrictMono t := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try contradiction
    exact (show (0 : ℝ) < 1 from one_pos)
  have hd := (conditionalDuality 1 (Real.pi / 2) 4 one_pos (by positivity) hperiod
    c h hi hs).2.2.2.2 ⟨1, one_pos⟩ ⟨5, by norm_num⟩ ⟨1, one_pos⟩ 2 t ht 0 1 rfl
  have hq : (↑((5 : ℝ) * 1 - 1 * (1 - 0)) : ℂ) = 4 := by norm_num
  rw [← hq]
  apply hd.2
  change (∫ r in (0 : ℝ)..1, ∫ s, h s * signal 4 1 (Pi.single 0 2) (r - s)) = _
  rw [unit_input]
  norm_num [h, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 4), t]
