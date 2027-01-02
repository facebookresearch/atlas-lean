/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DriftDivisionEvolution.CoreGraph
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The free resolvent on finite smooth data

On a nonempty sector integrate the discounted translate over a fixed compact time interval.
Choose its endpoint beyond the first-coordinate projection of the support. The equation is
needed on the orthant only, but the resulting function is continuously differentiable with
compact support on the whole sector. The empty sector requires no translation.
-/

open MeasureTheory Set Filter Topology

namespace Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck

noncomputable section

variable {k : ℕ} {g : (Fin k → ℝ) → ℝ} {a T : ℝ}

private def kernel (a : ℝ) (g : (Fin k → ℝ) → ℝ) (x : Fin k → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-a * t) * g (x + t • (1 : Fin k → ℝ))

private def spatial (a : ℝ) (g : (Fin k → ℝ) → ℝ) (x : Fin k → ℝ) (t : ℝ) :=
  Real.exp (-a * t) • fderiv ℝ g (x + t • (1 : Fin k → ℝ))

private def step (a T : ℝ) (g : (Fin k → ℝ) → ℝ) (x : Fin k → ℝ) : ℝ :=
  ∫ t in Icc (0 : ℝ) T, kernel a g x t

private theorem kernel_smooth (a : ℝ) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (Function.uncurry (kernel a g)) := by
  unfold Function.uncurry kernel
  fun_prop

private theorem spatial_continuous (a : ℝ) (hg : ContDiff ℝ 1 g) :
    Continuous (Function.uncurry (spatial a g)) := by
  have hd := hg.continuous_fderiv one_ne_zero
  unfold Function.uncurry spatial
  fun_prop

private theorem kernel_space (a : ℝ) (hg : ContDiff ℝ 1 g) (x : Fin k → ℝ) (t : ℝ) :
    fderiv ℝ (fun y => kernel a g y t) x = spatial a g x t := by
  have hd : DifferentiableAt ℝ (fun y => g (y + t • (1 : Fin k → ℝ))) x :=
    (hg.differentiable one_ne_zero).differentiableAt.comp x (by fun_prop)
  unfold kernel spatial
  rw [fderiv_const_mul hd, fderiv_comp_add_right]

private theorem kernel_time (a : ℝ) (hg : ContDiff ℝ 1 g) (x : Fin k → ℝ) (t : ℝ) :
    HasDerivAt (kernel a g x) (spatial a g x t 1 - a * kernel a g x t) t := by
  have hx : HasDerivAt (fun s : ℝ => x + s • (1 : Fin k → ℝ)) 1 t := by
    simpa using ((hasDerivAt_id' t).smul_const (1 : Fin k → ℝ)).const_add x
  have hd := (hg.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hx
  have he := ((hasDerivAt_id' t).const_mul (-a)).exp
  convert! he.mul hd using 1
  simp only [kernel, spatial, smul_apply, smul_eq_mul, Function.comp_apply]
  ring

private theorem step_deriv (a T : ℝ) (hg : ContDiff ℝ 1 g) (x : Fin k → ℝ) :
    HasFDerivAt (step a T g) (∫ t in Icc (0 : ℝ) T, spatial a g x t) x := by
  have h := hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (f := kernel a g) (x₀ := x)
    (μ := volume) univ_mem (isCompact_Icc (a := (0 : ℝ)) (b := T))
    measure_Icc_lt_top.ne (Subset.refl _) (kernel_smooth a hg).contDiffOn
  simp only [kernel_space a hg] at h
  exact h

private theorem step_smooth (a T : ℝ) (hg : ContDiff ℝ 1 g) : ContDiff ℝ 1 (step a T g) := by
  apply contDiff_one_iff_fderiv.mpr
  refine ⟨fun x => (step_deriv a T hg x).differentiableAt, ?_⟩
  rw [show fderiv ℝ (step a T g) = (fun x => ∫ t in Icc (0 : ℝ) T, spatial a g x t)
    from funext fun x => (step_deriv a T hg x).fderiv]
  exact continuous_parametric_integral_of_continuous (f := spatial a g)
    (spatial_continuous a hg) isCompact_Icc

private theorem step_compact (a T : ℝ) (hc : HasCompactSupport g) :
    HasCompactSupport (step a T g) := by
  obtain ⟨K, hK, hzero⟩ := exists_compact_iff_hasCompactSupport.mpr hc
  let f (p : (Fin k → ℝ) × ℝ) := p.1 - p.2 • (1 : Fin k → ℝ)
  refine exists_compact_iff_hasCompactSupport.mp ⟨f '' (K ×ˢ Icc 0 T),
    (hK.prod isCompact_Icc).image (show Continuous f by unfold f; fun_prop), ?_⟩
  intro x hx
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
  apply mul_eq_zero_of_right
  apply hzero
  intro ht'
  exact hx ⟨(x + t • (1 : Fin k → ℝ), t), ⟨ht', ht⟩, add_sub_cancel_right _ _⟩

private theorem step_eq (a : ℝ) (hT : 0 ≤ T) (hg : ContDiff ℝ 1 g) (x : Fin k → ℝ)
    (hz : g (x + T • (1 : Fin k → ℝ)) = 0) :
    a * step a T g x - fderiv ℝ (step a T g) x 1 = g x := by
  have hc : Continuous (kernel a g x) :=
    (kernel_smooth a hg).continuous.comp (continuous_const.prodMk continuous_id)
  have hs : Continuous (spatial a g x) :=
    (spatial_continuous a hg).comp (continuous_const.prodMk continuous_id)
  have hd : Continuous (fun t => spatial a g x t 1) := hs.clm_apply continuous_const
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => kernel_time a hg x t)
    ((hd.sub (continuous_const.mul hc)).intervalIntegrable 0 T (μ := volume))
  rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc,
    integral_sub hd.integrableOn_Icc (hc.integrableOn_Icc.const_mul a), integral_const_mul] at he
  have hzero : kernel a g x T = 0 := by simp [kernel, hz]
  have hstart : kernel a g x 0 = g x := by simp [kernel]
  rw [hzero, hstart] at he
  rw [(step_deriv a T hg x).fderiv, ContinuousLinearMap.integral_apply hs.integrableOn_Icc]
  unfold step
  linarith

private theorem sector_step (ha : 0 < a) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (hp : ∀ x, 0 ≤ g x) (hs : ∀ (e : Equiv.Perm (Fin k)) x, g (x ∘ e) = g x) :
    ∃ f : (Fin k → ℝ) → ℝ, ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ (∀ x, 0 ≤ f x) ∧
      (∀ (e : Equiv.Perm (Fin k)) x, f (x ∘ e) = f x) ∧ (g = 0 → f = 0) ∧
      ∀ x ∈ orthant k, a * f x - fderiv ℝ f x 1 = g x := by
  cases k with
  | zero =>
    refine ⟨fun x => a⁻¹ * g x, contDiff_const.mul hg, hc.comp_left (g := fun x => a⁻¹ * x)
      (mul_zero _), fun x => mul_nonneg (inv_nonneg.mpr ha.le) (hp x), ?_, ?_, ?_⟩
    · intro e x
      exact congrArg (a⁻¹ * ·) (hs e x)
    · intro h
      funext x
      simp [h]
    · intro x _
      rw [show (1 : Fin 0 → ℝ) = 0 from Subsingleton.elim _ _, map_zero, sub_zero,
        mul_inv_cancel_left₀ ha.ne']
  | succ k =>
    obtain ⟨K, hK, hzero⟩ := exists_compact_iff_hasCompactSupport.mpr hc
    obtain ⟨B, hB⟩ := hK.bddAbove_image (continuous_apply (0 : Fin (k + 1))).continuousOn
    let T := max B 0 + 1
    have hT : 0 ≤ T := by unfold T; linarith [le_max_right B 0]
    refine ⟨step a T g, step_smooth a T hg, step_compact a T hc, ?_, ?_, ?_, ?_⟩
    · intro x
      exact integral_nonneg (fun t => mul_nonneg (Real.exp_pos _).le (hp _))
    · intro e x
      apply integral_congr_ae
      filter_upwards with t
      exact congrArg (Real.exp (-a * t) * ·) (hs e (x + t • 1))
    · intro h
      funext x
      simp [step, kernel, h]
    · intro x hx
      apply step_eq a hT hg x
      apply hzero
      intro hmem
      have hb : (x + T • (1 : Fin (k + 1) → ℝ)) 0 ≤ B := hB (mem_image_of_mem _ hmem)
      have hx' : 0 ≤ x 0 := hx 0 (mem_univ _)
      simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, T] at hb
      linarith [le_max_left B 0]

/-- For positive resolvent parameter `r` and nonnegative death rate `m`, every nonnegative
core function `u` has a nonnegative core preimage under `r + m n` minus the drift, on each
orthant, where `n` is the number of coordinates. -/
public theorem CoreData.free_step {u : LabelledConfig → ℝ} (hu : CoreData u)
    (hp : ∀ γ, 0 ≤ u γ) {r m : ℝ} (hr : 0 < r) (hm : 0 ≤ m) :
    ∃ f, CoreData f ∧ (∀ γ, 0 ≤ f γ) ∧ ∀ k, ∀ x ∈ orthant k,
      (r + m * k) * f ⟨k, x⟩ - drift f ⟨k, x⟩ = u ⟨k, x⟩ := by
  choose f hd hc hpos hs hz he using fun n : ℕ =>
    sector_step (show 0 < r + m * n by positivity) (hu.smooth n) (hu.compact n)
      (fun x => hp ⟨n, x⟩) (hu.symm n)
  let F (γ : LabelledConfig) := f γ.1 γ.2
  have hF : CoreData F := by
    obtain ⟨N, hN⟩ := hu.cutoff
    refine ⟨hs, ⟨N, ?_⟩, hd, hc⟩
    intro n hn x
    exact congrFun (hz n (funext (hN n hn))) x
  refine ⟨F, hF, fun γ => hpos _ _, fun k x hx => ?_⟩
  rw [hF.drift_eq]
  exact he k x hx

end

end Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck
