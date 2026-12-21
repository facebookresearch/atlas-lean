/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
import MathlibExt.Analysis.MellinTransform.GaussianContinuation
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
/-!
# Gaussian continuation at a pole, a removable point and a nonreal convergent parameter
The zero-tilt normal form takes value zero at its genuine pole `s = -2`.
The removable point `s = -1` has the analytic value, while a nonreal positive
half-plane parameter agrees with the original convergent Mellin integral.
-/
noncomputable section
open Set Filter Complex
open scoped Topology
namespace MathlibExtTest.GaussianContinuationSmoke
private theorem half_not_neg_nat (n : ℕ) : (-1 / 2 : ℂ) ≠ -(n : ℂ) := by
  intro h
  have hr := congrArg Complex.re h
  by_cases hn : n = 0
  · subst n
    norm_num at hr
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
    norm_num at hr
    linarith
private def zeroTiltNormal (s : ℂ) : ℂ := (2 : ℂ) ^ (s / 2 - 1) * Gamma (s / 2)
private theorem zeroTiltNormal_nf : MeromorphicNFAt zeroTiltNormal (-2 : ℂ) := by
  have hhalf : MeromorphicNFAt (fun s : ℂ => Gamma (s / 2)) (-2) := by
    have hGamma : MeromorphicNFAt Gamma ((-2 : ℂ) / 2) := by
      rw [show (-2 : ℂ) / 2 = -1 by norm_num]
      exact MeromorphicNFOn.Gamma (mem_univ (-1 : ℂ))
    simpa only [Function.comp_def] using hGamma.comp_analyticAt
      (g := fun s : ℂ => s / 2) (x := (-2 : ℂ)) (by fun_prop)
  have hp : AnalyticAt ℂ (fun s : ℂ => (2 : ℂ) ^ (s / 2 - 1)) (-2) := by
    simp_rw [cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
    fun_prop
  have hn : (2 : ℂ) ^ ((-2 : ℂ) / 2 - 1) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  have h := hhalf.smul_analytic hp hn
  have heq : (fun s : ℂ => (2 : ℂ) ^ (s / 2 - 1)) •
      (fun s : ℂ => Gamma (s / 2)) = zeroTiltNormal := by
    funext s
    simp only [Pi.mul_apply, smul_eq_mul, zeroTiltNormal]
  rw [heq] at h
  exact h
private theorem zeroTilt_germ :
    gaussianLaplaceMellinContinuation 0 =ᶠ[𝓝[≠] (-2 : ℂ)] zeroTiltNormal := by
  have hc : ContinuousAt (fun s : ℂ => Gamma ((s + 1) / 2)) (-2) := by
    have hg := continuousAt_Gamma (-1 / 2 : ℂ) half_not_neg_nat
    have hh : ContinuousAt (fun s : ℂ => (s + 1) / 2) (-2) := by fun_prop
    have heq : ((-2 : ℂ) + 1) / 2 = -1 / 2 := by norm_num
    exact hg.comp_of_eq hh heq
  have hn : ∀ᶠ s : ℂ in 𝓝[≠] (-2), Gamma ((s + 1) / 2) ≠ 0 := by
    have hnonzero : Gamma (((-2 : ℂ) + 1) / 2) ≠ 0 := by
      rw [show ((-2 : ℂ) + 1) / 2 = -1 / 2 by norm_num]
      exact Gamma_ne_zero half_not_neg_nat
    exact (hc.eventually_ne hnonzero).filter_mono nhdsWithin_le_nhds
  have raw := gaussianLaplaceMellinContinuation_eventuallyEq_raw (0 : ℂ) (-2 : ℂ)
  filter_upwards [raw, hn] with s hs hGamma
  rw [hs]
  simpa [zeroTiltNormal] using Gamma_mul_parabolicCylinderU_zero s hGamma
example : gaussianLaplaceMellinContinuation (0 : ℂ) (-2 : ℂ) = 0 := by
  have hNF := meromorphicNFOn_gaussianLaplaceMellinContinuation (0 : ℂ) (mem_univ (-2 : ℂ))
  have h := (hNF.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds zeroTiltNormal_nf).mp zeroTilt_germ
  rw [h.eq_of_nhds]
  change (2 : ℂ) ^ ((-2 : ℂ) / 2 - 1) * Gamma ((-2 : ℂ) / 2) = 0
  have hGamma : Gamma ((-2 : ℂ) / 2) = 0 := by
    convert Gamma_neg_nat_eq_zero 1 using 1; norm_num
  rw [hGamma, mul_zero]

example : ¬ AnalyticAt ℂ (gaussianLaplaceMellinContinuation (0 : ℂ)) (-2 : ℂ) := by
  intro ha
  have hNF := meromorphicNFOn_gaussianLaplaceMellinContinuation (0 : ℂ) (mem_univ (-2 : ℂ))
  have heq := (hNF.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds zeroTiltNormal_nf).mp zeroTilt_germ
  have hg : AnalyticAt ℂ zeroTiltNormal (-2 : ℂ) := ha.congr heq
  have hp : AnalyticAt ℂ (fun s : ℂ => (2 : ℂ) ^ (s / 2 - 1)) (-2) := by
    simp_rw [cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
    fun_prop
  have hn : (2 : ℂ) ^ ((-2 : ℂ) / 2 - 1) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  have hh := (hp.inv hn).mul hg
  have hhalf : AnalyticAt ℂ (fun s : ℂ => Gamma (s / 2)) (-2) := by
    apply hh.congr
    filter_upwards [] with s
    simp [zeroTiltNormal, cpow_ne_zero_iff.mpr (Or.inl (by norm_num : (2 : ℂ) ≠ 0))]
  have hGamma : AnalyticAt ℂ Gamma (-1 : ℂ) := by
    have hh : AnalyticAt ℂ (fun s : ℂ => Gamma (s / 2)) (2 * (-1 : ℂ)) := by
      simpa using hhalf
    have hcomp := hh.comp (f := fun s : ℂ => 2 * s) (x := (-1 : ℂ)) (by fun_prop)
    have heq : ((fun s : ℂ => Gamma (s / 2)) ∘ fun s : ℂ => 2 * s) = Gamma := by
      funext s
      simp only [Function.comp_def, mul_div_cancel_left₀ _ (by norm_num : (2 : ℂ) ≠ 0)]
    rw [heq] at hcomp
    exact hcomp
  have hbad : ¬ ContinuousAt Gamma (-1 : ℂ) := by
    convert not_continuousAt_Gamma_neg_nat 1 using 1; norm_num
  exact hbad hGamma.continuousAt

example :
    gaussianLaplaceMellinContinuation (0 : ℂ) (-1 : ℂ) =
      (2 : ℂ) ^ (-3 / 2 : ℂ) * Gamma (-1 / 2 : ℂ) :=
  gaussianLaplaceMellinContinuation_zero_neg_one

example :
    gaussianLaplaceMellinContinuation (Complex.I : ℂ) (1 + Complex.I : ℂ) =
      mellin (fun t : ℝ => exp (-(t : ℂ) ^ 2 / 2 - Complex.I * (t : ℂ)))
        (1 + Complex.I : ℂ) := by
  exact gaussianLaplaceMellinContinuation_eq_mellin Complex.I (1 + Complex.I) (by norm_num)

end MathlibExtTest.GaussianContinuationSmoke
