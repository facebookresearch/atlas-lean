/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.PlasmaIdentifiabilityTwoSite
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Tests: the unit step plasma profile `1` for `t ≥ 0` (`0` before), which jumps at `t = 0`.
Its site profiles `1 - exp (-k * t)` at rates `1` and `2` are nonzero and differ, so the
single-site conclusion gives a different plasma profile for the same site profile, the pair
identifies the rates and the plasma, the zero plasma gives zero profiles, and the profiles
differ exactly when the plasma is nonzero. -/

namespace DomainsTest.Biology.PlasmaIdentifiabilityTwoSite

open Real Set
open WantedExt.Biology.PlasmaIdentifiabilityTwoSiteWanted

/- A unit step of plasma at time `0`: the profile `1` for `t ≥ 0`, `0` before. -/
private noncomputable def stepPlasma : ℝ → ℝ := fun t => if t < 0 then 0 else 1

/- The site profile for the step plasma at rate `k`: `1 - exp (-k * t)` for `t ≥ 0` and `0`
before, written with `max t 0` so that it is visibly continuous. -/
private noncomputable def siteProf (k : ℝ) : ℝ → ℝ := fun t => 1 - exp (-k * max t 0)

private theorem continuous_siteProf (k : ℝ) : Continuous (siteProf k) :=
  continuous_const.sub (Real.continuous_exp.comp
    ((continuous_id.max continuous_const).const_mul (-k)))

private theorem siteProf_of_neg {k t : ℝ} (ht : t < 0) : siteProf k t = 0 := by
  simp [siteProf, max_eq_right (le_of_lt ht)]

private theorem siteProf_of_nonneg {k t : ℝ} (ht : 0 ≤ t) :
    siteProf k t = 1 - exp (-k * t) := by
  simp [siteProf, max_eq_left ht]

/- The step plasma with its exponential site profile is a single-site solution at every
positive rate: before onset both are locally zero, while at and after onset the profile
agrees with the smooth function `1 - exp (-k * t)`. -/
open Filter Topology in
private theorem isSingleSiteSolution_siteProf {k : ℝ} (hk : 0 < k) :
    IsSingleSiteSolution k stepPlasma (siteProf k) := by
  refine ⟨hk, ?_, ?_, continuous_siteProf k, ?_⟩
  · intro t ht
    exact ⟨ite_eq_left ht, siteProf_of_neg ht⟩
  · rw [siteProf_of_nonneg (le_refl 0)]
    simp
  · intro t
    by_cases ht : t < 0
    · have hCP : stepPlasma t = 0 := ite_eq_left ht
      have hC : siteProf k t = 0 := siteProf_of_neg ht
      have hval : k * (stepPlasma t - siteProf k t) = 0 := by
        rw [hCP, hC, sub_zero, mul_zero]
      have heq : siteProf k =ᶠ[𝓝[Ici t] t] (fun _ => (0 : ℝ)) :=
        eventually_nhdsWithin_iff.mpr
          (Filter.eventually_of_mem (Iio_mem_nhds ht) (fun x hx _ => by
            have hx' : x < 0 := hx
            simp [siteProf, max_eq_right (le_of_lt hx')]))
      have hC0 : siteProf k t = (fun _ => (0 : ℝ)) t := siteProf_of_neg ht
      have hconst : HasDerivWithinAt (fun _ => (0 : ℝ)) 0 (Ici t) t :=
        hasDerivWithinAt_const t (Ici t) 0
      have hderiv0 : HasDerivWithinAt (siteProf k) 0 (Ici t) t :=
        hconst.congr_of_eventuallyEq heq hC0
      exact hderiv0.congr_deriv hval.symm
    · have ht : 0 ≤ t := not_lt.mp ht
      have hCP : stepPlasma t = 1 := ite_eq_right (not_lt.mpr ht)
      have hexp : HasDerivAt (fun x : ℝ => exp (-k * x)) (exp (-k * t) * (-k * 1)) t :=
        ((hasDerivAt_id t).const_mul (-k)).exp
      have hDsmooth : HasDerivAt (fun x : ℝ => 1 - exp (-k * x)) (k * exp (-k * t)) t :=
        (HasDerivAt.const_sub 1 hexp).congr_deriv (by ring)
      have heq : siteProf k =ᶠ[𝓝[Ici t] t] (fun x => 1 - exp (-k * x)) :=
        eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall (fun x hx => by
          have hx' : t ≤ x := hx
          have hmax : max x 0 = x := max_eq_left (le_trans ht hx')
          simp [siteProf, hmax]))
      have hx0 : siteProf k t = (fun x => 1 - exp (-k * x)) t := siteProf_of_nonneg ht
      have hderiv : HasDerivWithinAt (siteProf k) (k * exp (-k * t)) (Ici t) t :=
        hDsmooth.hasDerivWithinAt.congr_of_eventuallyEq heq hx0
      have hval : k * exp (-k * t) = k * (stepPlasma t - siteProf k t) := by
        rw [hCP, siteProf_of_nonneg ht]
        ring
      exact hderiv.congr_deriv hval

private theorem isTwoSiteSolution_step :
    IsTwoSiteSolution 1 2 stepPlasma (siteProf 1) (siteProf 2) :=
  ⟨isSingleSiteSolution_siteProf one_pos, isSingleSiteSolution_siteProf two_pos⟩

private theorem siteProf_one_ne_zero : siteProf 1 ≠ 0 := by
  intro h
  have h1 := congrFun h 1
  rw [siteProf_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)] at h1
  simp only [Pi.zero_apply] at h1
  have he : exp (-(1 : ℝ) * 1) = exp 0 := by
    rw [Real.exp_zero]
    linarith
  have hcontra := Real.exp_injective he
  norm_num at hcontra

private theorem siteProf_ne : siteProf 1 ≠ siteProf 2 := by
  intro h
  have h1 := congrFun h 1
  rw [siteProf_of_nonneg (by norm_num : (0 : ℝ) ≤ 1),
    siteProf_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)] at h1
  have he : exp (-(1 : ℝ) * 1) = exp (-(2 : ℝ) * 1) := by linarith
  have hcontra := Real.exp_injective he
  norm_num at hcontra

private theorem stepPlasma_ne_zero : stepPlasma ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [stepPlasma] at h0

private theorem isSingleSiteSolution_zero (k : ℝ) (hk : 0 < k) :
    IsSingleSiteSolution k 0 0 := by
  have h0fun : (0 : ℝ → ℝ) = fun _ => 0 := rfl
  rw [h0fun]
  refine ⟨hk, fun t _ => ⟨rfl, rfl⟩, rfl, continuous_const, fun t => ?_⟩
  have hconst : HasDerivWithinAt (fun _ => (0 : ℝ)) 0 (Ici t) t :=
    hasDerivWithinAt_const t (Ici t) 0
  exact hconst.congr_deriv (by simp)

private theorem isTwoSiteSolution_zero : IsTwoSiteSolution 1 2 0 0 0 :=
  ⟨isSingleSiteSolution_zero 1 one_pos, isSingleSiteSolution_zero 2 two_pos⟩

/-- Single site: the rate-`1` profile of the step also arises from a different plasma
profile. -/
example : ∃ k' : ℝ, ∃ CP' : ℝ → ℝ,
    IsSingleSiteSolution k' CP' (siteProf 1) ∧ CP' ≠ stepPlasma :=
  plasma_identifiability_two_site.1 _ _ _ (isSingleSiteSolution_siteProf one_pos)
    siteProf_one_ne_zero

/-- Two sites at rates `1` and `2` identify the step plasma: any other parameters giving the
same pair coincide. -/
example {k₁' k₂' : ℝ} {CP' : ℝ → ℝ}
    (h' : IsTwoSiteSolution k₁' k₂' CP' (siteProf 1) (siteProf 2)) (hkk' : k₁' ≠ k₂') :
    k₁' = 1 ∧ k₂' = 2 ∧ CP' = stepPlasma := by
  have h := plasma_identifiability_two_site.2.1 1 2 k₁' k₂' stepPlasma CP' (siteProf 1)
    (siteProf 2) isTwoSiteSolution_step h' (by norm_num) hkk' siteProf_ne
  exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

/-- The zero profiles with zero plasma form a two-site solution at rates `1` and `2`. -/
example : IsTwoSiteSolution 1 2 0 0 0 := isTwoSiteSolution_zero

/-- Zero input: with plasma `0` at rates `1` and `2`, both site profiles are zero. -/
example {C1 C2 : ℝ → ℝ} (h : IsTwoSiteSolution 1 2 0 C1 C2) : C1 = 0 ∧ C2 = 0 :=
  plasma_identifiability_two_site.2.2.1 1 2 0 C1 C2 h rfl

/-- The step gives different profiles at rates `1` and `2`, so the plasma is nonzero. -/
example : stepPlasma ≠ 0 :=
  (plasma_identifiability_two_site.2.2.2 1 2 stepPlasma (siteProf 1) (siteProf 2)
    isTwoSiteSolution_step (by norm_num)).mp siteProf_ne

/-- The step plasma is nonzero, so the profiles at rates `1` and `2` differ. -/
example : siteProf 1 ≠ siteProf 2 :=
  (plasma_identifiability_two_site.2.2.2 1 2 stepPlasma (siteProf 1) (siteProf 2)
    isTwoSiteSolution_step (by norm_num)).mpr stepPlasma_ne_zero

end DomainsTest.Biology.PlasmaIdentifiabilityTwoSite
