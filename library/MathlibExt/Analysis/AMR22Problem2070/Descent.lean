/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.AMR22Problem2070.Proper
import MathlibExt.Analysis.AMR22Problem2070.DegreeOne
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # Descent of the two exponential functions through the sewn coordinate -/

@[expose] public section

namespace MathlibExt.Analysis.BankLaine

open _root_.Complex Topology Set ConformalWelding
open Filter hiding join

/-- The derivative of the upper model, in zero-free factored form. -/
private theorem upper_deriv (z : ℂ) : HasDerivAt upper (exp (3 * z + exp z) / 2) z := by
  have he := hasDerivAt_exp z
  refine (((he.const_sub 1).add ((he.pow 2).div_const 2)).mul he.cexp).congr_deriv ?_
  rw [exp_add, show (3 : ℂ) = (↑(3 : ℕ) : ℂ) by norm_num, exp_nat_mul]
  simp only [Pi.add_apply, Pi.pow_apply]
  ring

private lemma lower_deriv (z : ℂ) : HasDerivAt lower (exp (exp z) * exp z) z :=
  (hasDerivAt_exp z).cexp

private lemma models : HolomorphicPair seam (upper, lower) := by
  have hu : Differentiable ℂ upper := fun z => (upper_deriv z).differentiableAt
  have hl : Differentiable ℂ lower := fun z => (lower_deriv z).differentiableAt
  refine ⟨hu.differentiableOn, hl.differentiableOn, match_models, ?_⟩
  intro x e he hx
  refine ⟨lower, hl.analyticAt _, ?_, Eventually.of_forall fun _ _ => rfl⟩
  have ha := (hl.analyticAt (e x)).comp (he.analytic x hx)
  rcases (hu.analyticAt (x : ℂ)).eventually_eq_or_eventually_ne ha with h | h
  · exact h.mono fun z hz _ => hz
  · rw [eventually_nhdsWithin_iff] at h
    have ht := (continuous_ofReal.tendsto x).eventually
      (h.and (e.open_source.eventually_mem hx))
    obtain ⟨t, ⟨h₁, h₂⟩, h₃⟩ := ((ht.filter_mono (nhdsWithin_le_nhds (s := {x}ᶜ))).and
      self_mem_nhdsWithin).exists
    exact (h₁ (fun ht' => h₃ (ofReal_injective ht'))
      ((match_models t).trans (congrArg lower (he.trace t h₂).symm))).elim

private lemma no_critical {W : Pair} (hw : Sewn W) {F : ℂ → ℂ} (hf : Differentiable ℂ F)
    (he : ∀ z, F (join W z) = join (upper, lower) z) (ho : Function.Surjective (join W)) :
    ∀ w, deriv F w ≠ 0 := by
  intro w hn
  obtain ⟨z, rfl⟩ := ho w
  rcases lt_trichotomy 0 z.im with hz | hz | hz
  · have hu : {u : ℂ | 0 < u.im} ∈ 𝓝 z :=
      (isOpen_lt continuous_const continuous_im).mem_nhds hz
    have h : F ∘ W.1 =ᶠ[𝓝 z] upper := by
      filter_upwards [hu] with u h
      simpa only [Function.comp_apply, join, ite_eq_left (show 0 < u.im from h)] using he u
    have hh := ((hf (W.1 z)).hasDerivAt.comp z
      (hw.1.above.differentiableAt hu).hasDerivAt).congr_of_eventuallyEq h.symm
    rw [join, ite_eq_left hz] at hn
    have h₁ := hh.unique (upper_deriv z)
    rw [hn, zero_mul] at h₁
    exact (div_ne_zero (exp_ne_zero _) (two_ne_zero : (2 : ℂ) ≠ 0)) h₁.symm
  · obtain ⟨x, hx⟩ := seam_bounds.2.1 z.re
    have heq : (seam x : ℂ) = z := by
      rw [hx]
      apply _root_.Complex.ext <;> simp [hz.symm]
    obtain ⟨e, hchart, hmem⟩ := seam_chart x
    obtain ⟨V, hv, -, hh⟩ := hw.1.germ x e hchart hmem
    rw [heq] at hv hh
    have hV : V z = join W z := by
      rw [join, ite_eq_right (not_lt.mpr hz.symm.le)]
      exact (hh.self_of_nhds hz.symm.le).symm
    have h : (fun r : ℝ => F (V r)) =ᶠ[𝓝 z.re] fun r => lower r := by
      have hz' : (z.re : ℂ) = z := by apply _root_.Complex.ext <;> simp [hz.symm]
      filter_upwards [(continuous_ofReal.tendsto z.re).eventually (show ∀ᶠ u in 𝓝 (z.re : ℂ),
        u.im ≤ 0 → W.2 u = V u by rwa [hz'])] with r hr
      rw [← hr (by simp)]
      simpa [join] using he (r : ℂ)
    have hdz := (hf _).hasDerivAt.comp z hv.differentiableAt.hasDerivAt
    have ht : (z.re : ℂ) = z := by apply _root_.Complex.ext <;> simp [hz.symm]
    have hu : HasDerivAt (F ∘ V) (deriv F (V z) * deriv V z) (z.re : ℂ) := by
      rw [ht]
      exact hdz
    have h₁ := (hu.comp_ofReal.congr_of_eventuallyEq h.symm).unique (lower_deriv _).comp_ofReal
    rw [hV, hn, zero_mul] at h₁
    exact (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)) h₁.symm
  · have hu : {u : ℂ | u.im < 0} ∈ 𝓝 z :=
      (isOpen_lt continuous_im continuous_const).mem_nhds hz
    have h : F ∘ W.2 =ᶠ[𝓝 z] lower := by
      filter_upwards [hu] with u h
      simpa only [Function.comp_apply, join,
        ite_eq_right (not_lt.mpr (le_of_lt (show u.im < 0 from h)))] using he u
    have hh := ((hf (W.2 z)).hasDerivAt.comp z
      (hw.1.below.differentiableAt hu).hasDerivAt).congr_of_eventuallyEq h.symm
    rw [join, ite_eq_right (not_lt.mpr hz.le)] at hn
    have h₁ := hh.unique (lower_deriv z)
    rw [hn, zero_mul] at h₁
    exact (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)) h₁.symm

/-- The join of a sewn pair is onto. There is an entire function with nowhere vanishing
derivative that gives the upper model through the first member on the open upper half-plane
and the lower model through the second on the closed lower half-plane. -/
theorem Sewn.descend {W : Pair} (hw : Sewn W) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ z, deriv F z ≠ 0) ∧
      (∀ z : ℂ, 0 < z.im → F (W.1 z) = upper z) ∧
      (∀ z : ℂ, z.im ≤ 0 → F (W.2 z) = lower z) ∧ Function.Surjective (join W) := by
  obtain ⟨p, hp, hi⟩ := hw.singleton
  obtain ⟨ho, F, hf, h⟩ := descend_pair hw.1 models (parameter_exists seamIso seam_chart)
    hw.proper.isClosedMap hp hi
  have he (z : ℂ) : F (join W z) = join (upper, lower) z := by
    obtain ⟨t, rfl⟩ := native_bijective.2 z
    rw [← physical_eq, ← physical_eq, h]
  have hs : Function.Surjective (join W) := by
    intro w
    obtain ⟨t, ht⟩ := ho w
    exact ⟨nativePoint t, (physical_eq W t).symm.trans ht⟩
  refine ⟨F, hf, no_critical hw hf he hs, ?_, ?_, hs⟩
  · intro z hz; simpa only [join, ite_eq_left hz] using he z
  · intro z hz; simpa only [join, ite_eq_right (not_lt.mpr hz)] using he z

end MathlibExt.Analysis.BankLaine
