/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Physiology.HPAAxis
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Tests for the HPA axis model

An exponential delay and exponential feedbacks give a model at the threshold for the
receptor bound. Zero cortisol is impossible at equilibrium, even with a nonnegative history.
-/

namespace Domains.Biology.Physiology.HPAAxis

open MeasureTheory Set Real

private noncomputable def exponentialKernel : DelayKernel where
  h s := exp (-s)
  nonneg _ _ := (exp_pos _).le
  bounded := ⟨1, fun _ hs => exp_le_one_iff.mpr (neg_nonpos.mpr hs)⟩
  piecewise _ _ := ⟨∅, fun _ _ _ => (continuous_exp.comp continuous_neg).continuousWithinAt⟩
  integrable := (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr (integrableOn_exp_neg_Ioi 0)
  mass := by rw [integral_Ici_eq_integral_Ioi, integral_exp_neg_Ioi_zero]
  mean := by
    apply (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
    simpa only [Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_rpow (s := 1) (p := 1) (by norm_num) one_pos

example : ∃ p : AxisModel, p.k₄ * (p.ξ + 1) / p.w₄ = 1 ∧ ∃ a b c d, IsEquilibrium p a b c d := by
  have hanti : StrictAntiOn (fun s : ℝ => exp (-s)) (Ici 0) :=
    fun _ _ _ _ h => exp_lt_exp.mpr (neg_lt_neg h)
  have hmap : MapsTo (fun s : ℝ => exp (-s)) (Ici 0) (Ioc 0 1) :=
    fun _ h => ⟨exp_pos _, exp_le_one_iff.mpr (neg_nonpos.mpr h)⟩
  let p : AxisModel := {
    k₁ := 1, k₂ := 1, k₃ := 1, k₄ := 1, w₁ := 1, w₂ := 1, w₃ := 1, w₄ := 2, ξ := 1
    hk₁ := one_pos, hk₂ := one_pos, hk₃ := one_pos, hk₄ := one_pos, hξ := one_pos
    hw₁ := one_pos, hw₂ := one_pos, hw₃ := one_pos, hw₄ := two_pos
    h₁ := exponentialKernel, h₂ := exponentialKernel, h₃₁ := exponentialKernel
    h₃₂ := exponentialKernel, h₃₄ := exponentialKernel
    f₁ := fun s => exp (-s), f₂ := fun s => exp (-s), f₃ := fun s => 1 - exp (-s)
    smooth₁ := by fun_prop
    smooth₂ := by fun_prop
    smooth₃ := by fun_prop
    anti₁ := hanti, anti₂ := hanti
    mono₃ := fun _ ha _ hb h => sub_lt_sub_left (hanti ha hb h) _
    range₁ := hmap, range₂ := hmap
    range₃ := fun _ h => ⟨sub_nonneg.mpr (hmap h).2, sub_lt_self _ (hmap h).1⟩
    zero₁ := by simp
    zero₂ := by simp
    zero₃ := by simp }
  exact ⟨p, by norm_num [p], (invariant_box_and_equilibria p).2.1⟩

example (p : AxisModel) (a b d : ℝ) : ¬ IsEquilibrium p a b 0 d :=
  fun he => lt_irrefl _ ((invariant_box_and_equilibria p).2.2 a b 0 d he).2.1

example {p : AxisModel} {T : ℝ} {x y z r : ℝ → ℝ} (h : IsSolution p T x y z r) (hT : 0 ≤ T)
    (hR : p.k₄ * (p.ξ + 1) / p.w₄ = 1) (h₀ : r 0 = 1) : r T ∈ Icc 0 1 :=
  ((invariant_box_and_equilibria p).1 T x y z r h T ⟨hT, le_rfl⟩).2.2 hR.le h₀.le

-- Each input lies in the original domain: the extension disappears from all three equations.
example {p : AxisModel} {T t : ℝ} {x y z r : ℝ → ℝ} (h : IsSolution p T x y z r)
    (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt x (p.k₁ * p.f₁ (p.h₃₁.delay z t) - p.w₁ * x t) (Ici t) t ∧
    HasDerivWithinAt y (p.k₂ * p.f₂ (r t * p.h₃₂.delay z t) * p.h₁.delay x t - p.w₂ * y t)
      (Ici t) t ∧
    HasDerivWithinAt r (p.k₄ * (p.ξ + p.f₃ (r t * p.h₃₄.delay z t)) - p.w₄ * r t) (Ici t) t := by
  have hn := (invariant_box_and_equilibria p).1 T x y z r h
  have hr := (hn t ⟨ht.1, ht.2.le⟩).1.2.2.2
  have hz (s : ℝ) (hs : s ≤ t) : 0 ≤ z s := by
    rcases le_total s 0 with hneg | hpos
    · exact (h.history s hneg).2.2.1
    · exact (hn s ⟨hpos, hs.trans ht.2.le⟩).1.2.2.1
  have hd (K : DelayKernel) : 0 ≤ K.delay z t := delay_nonneg K hz
  simpa only [max_eq_right (hd p.h₃₁), max_eq_right (mul_nonneg hr (hd p.h₃₂)),
    max_eq_right (mul_nonneg hr (hd p.h₃₄))] using
    And.intro (h.dx t ht) (And.intro (h.dy t ht) (h.dr t ht))

end Domains.Biology.Physiology.HPAAxis
