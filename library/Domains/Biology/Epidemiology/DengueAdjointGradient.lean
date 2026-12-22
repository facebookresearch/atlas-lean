/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral


/-!
# Adjoint gradient of the dengue scheduling objective

The theorem `dengue_adjoint_gradient` differentiates the time-integrated
reproduction number for a smooth family of forward solutions with parameter-independent initial
state and a backward adjoint with zero terminal value. A private helper differentiates the
forward residual. Differentiation under the integral and the fundamental theorem of calculus
then identify the derivative with the integral of the adjoint applied to the parameter Jacobian.

Source: A. Vajdi, L. W. Cohnstaedt, C. M. Scoglio and H. Shakeri,
"Optimal scheduling of dengue vector control", arXiv (2026), Section 2 and Appendix,
Theorem A.1, https://doi.org/10.48550/arXiv.2605.12441; published in
Journal of Theoretical Biology 637 (2027), 112617,
https://doi.org/10.1016/j.jtbi.2026.112617.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped Topology
open scoped BigOperators

namespace Domains.Biology

private theorem residual_sensitivity
    {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (h : E → E → P → E) (x v : P → E) (p : P)
    (hd : DifferentiableAt ℝ (fun z : E × E × P => h z.1 z.2.1 z.2.2)
      (x p, v p, p))
    (hx : DifferentiableAt ℝ x p) (hv : DifferentiableAt ℝ v p)
    (hz : (fun q => h (x q) (v q) q) =ᶠ[𝓝 p] fun _ => 0) (dp : P) :
    fderiv ℝ (fun y => h y (v p) p) (x p) (fderiv ℝ x p dp) +
      fderiv ℝ (fun w => h (x p) w p) (v p) (fderiv ℝ v p dp) +
      fderiv ℝ (fun q => h (x p) (v p) q) p dp = 0 := by
  let L := fderiv ℝ (fun z : E × E × P => h z.1 z.2.1 z.2.2) (x p, v p, p)
  have hchain := hd.hasFDerivAt.comp p
    (hx.hasFDerivAt.prodMk (hv.hasFDerivAt.prodMk (hasFDerivAt_id (𝕜 := ℝ) p)))
  have hzero : HasFDerivAt (fun q => h (x q) (v q) q) 0 p :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : E) p).congr_of_eventuallyEq hz
  have hL : L (fderiv ℝ x p dp, fderiv ℝ v p dp, dp) = 0 := by
    simpa [Function.comp_def, L] using congrArg (fun f : P →L[ℝ] E => f dp) (hchain.unique hzero)
  have hy := (hd.hasFDerivAt.comp (x p)
    ((hasFDerivAt_id (𝕜 := ℝ) (x p)).prodMk
      ((hasFDerivAt_const (𝕜 := ℝ) (v p) (x p)).prodMk
        (hasFDerivAt_const (𝕜 := ℝ) p (x p))))).fderiv
  have hw := (hd.hasFDerivAt.comp (v p)
    ((hasFDerivAt_const (𝕜 := ℝ) (x p) (v p)).prodMk
      ((hasFDerivAt_id (𝕜 := ℝ) (v p)).prodMk (hasFDerivAt_const (𝕜 := ℝ) p (v p))))).fderiv
  have hq := (hd.hasFDerivAt.comp p
    ((hasFDerivAt_const (𝕜 := ℝ) (x p) p).prodMk
      ((hasFDerivAt_const (𝕜 := ℝ) (v p) p).prodMk (hasFDerivAt_id (𝕜 := ℝ) p)))).fderiv
  have hy' : fderiv ℝ (fun y => h y (v p) p) (x p) (fderiv ℝ x p dp) =
      L (fderiv ℝ x p dp, 0, 0) := by
    simpa [Function.comp_def, L] using congrArg (fun f : E →L[ℝ] E => f (fderiv ℝ x p dp)) hy
  have hw' : fderiv ℝ (fun w => h (x p) w p) (v p) (fderiv ℝ v p dp) =
      L (0, fderiv ℝ v p dp, 0) := by
    simpa [Function.comp_def, L] using congrArg (fun f : E →L[ℝ] E => f (fderiv ℝ v p dp)) hw
  have hq' : fderiv ℝ (fun q => h (x p) (v p) q) p dp = L (0, 0, dp) := by
    simpa [Function.comp_def, L] using congrArg (fun f : P →L[ℝ] E => f dp) hq
  rw [hy', hw', hq', ← map_add, ← map_add]
  simpa using hL

/-- Adjoint gradient of the time-integrated dengue reproduction number. The first state index
labels eggs, larvae, pupae, and adult female mosquitoes, in that order; each stage has `J`
sequential substates. The adult population is the sum of all adult substates.
`p : Fin m → ℝ` contains all intervention times; mortality and capacity profiles are encoded
in the residual `h`. All reproduction-number factors other than `N_H` may depend on time,
including through temperature. `N_H` is the human population, `n_B` the bites per gonotrophic
cycle, `gammaAE` the reciprocal cycle length, `gammaAD` adult mortality, `etaH` and `gammaV`
reciprocal intrinsic and extrinsic incubation periods, and `phiHV`, `phiVH` per-bite
transmission probabilities.

For a solution family with parameter-independent initial state satisfying `g`, let `K` be the
velocity Jacobian of `h` along the forward trajectory at `p`. A row-linear-map adjoint satisfies
`lambda' ∘ K = lambda ∘ (partial_x h - K') + partial_x R0`, with `lambda T = 0`.
Then the Fréchet derivative of the scheduling objective is the integral of
`lambda ∘ partial_p h`. Thus the same forward trajectory and backward adjoint determine every
intervention-time derivative.

This states the classical smooth-sensitivity form: continuity of the objective and its state
derivative, continuous parameter sensitivities of state and velocity, the mixed-derivative
identity, and time differentiability of `K` and the adjoint make differentiation under the
integral and integration by parts explicit. The gradient integrand is assumed integrable.

Source: A. Vajdi, L. W. Cohnstaedt, C. M. Scoglio and H. Shakeri,
"Optimal scheduling of dengue vector control", arXiv (2026), Section 2 and Appendix,
Theorem A.1, https://doi.org/10.48550/arXiv.2605.12441; published in
Journal of Theoretical Biology 637 (2027), 112617,
https://doi.org/10.1016/j.jtbi.2026.112617. -/
public theorem dengue_adjoint_gradient
    (m J : ℕ) (T : ℝ) (hT : 0 ≤ T) (p : Fin m → ℝ)
    (U : Set (Fin m → ℝ)) (hU : IsOpen U) (hp : p ∈ U)
    (N_H : ℝ) (n_B etaH phiHV phiVH gammaAE gammaAD gammaV : ℝ → ℝ)
    (R0 : ((Fin 4 × Fin J) → ℝ) → ℝ → ℝ)
    (hR0Formula : ∀ y t, R0 y t =
      (∑ j : Fin J, y (3, j)) / N_H * n_B t ^ 2 * gammaAE t ^ 2 * phiHV t * phiVH t *
        (gammaAD t)⁻¹ * (etaH t)⁻¹ * (1 + gammaAD t / gammaV t)⁻¹)
    (hR0Smooth : ∀ t ∈ Icc 0 T, ContDiff ℝ 1 (fun y => R0 y t))
    (hR0Continuous : ContinuousOn (fun z : ((Fin 4 × Fin J) → ℝ) × ℝ => R0 z.1 z.2)
      (univ ×ˢ Icc 0 T))
    (hR0GradientContinuous : ContinuousOn
      (fun z : ((Fin 4 × Fin J) → ℝ) × ℝ => fderiv ℝ (fun y => R0 y z.2) z.1)
      (univ ×ˢ Icc 0 T))
    (h : ((Fin 4 × Fin J) → ℝ) → ((Fin 4 × Fin J) → ℝ) → (Fin m → ℝ) → ℝ →
      ((Fin 4 × Fin J) → ℝ))
    (hh : ∀ t ∈ Icc 0 T, ContDiff ℝ 1
      (fun z : ((Fin 4 × Fin J) → ℝ) × ((Fin 4 × Fin J) → ℝ) × (Fin m → ℝ) =>
        h z.1 z.2.1 z.2.2 t))
    (x v : (Fin m → ℝ) → ℝ → ((Fin 4 × Fin J) → ℝ))
    (hxContinuous : ContinuousOn (fun z : (Fin m → ℝ) × ℝ => x z.1 z.2)
      (U ×ˢ Icc 0 T))
    (hxDifferentiable : ∀ q ∈ U, ∀ t ∈ Icc 0 T,
      DifferentiableAt ℝ (fun r => x r t) q)
    (hxSensitivityContinuous : ContinuousOn
      (fun z : (Fin m → ℝ) × ℝ => fderiv ℝ (fun q => x q z.2) z.1)
      (U ×ˢ Icc 0 T))
    (hvDifferentiable : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ (fun q => v q t) p)
    (hvSensitivityContinuous : ContinuousOn
      (fun t => fderiv ℝ (fun q => v q t) p) (Icc 0 T))
    (hvelocity : ∀ q ∈ U, ∀ t ∈ Icc 0 T, HasDerivAt (x q) (v q t) t)
    (hmixed : ∀ dp : Fin m → ℝ, ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s => fderiv ℝ (fun q => x q s) p dp)
        (fderiv ℝ (fun q => v q t) p dp) t)
    (hforward : ∀ q ∈ U, ∀ t ∈ Icc 0 T, h (x q t) (v q t) q t = 0)
    (x0 : (Fin 4 × Fin J) → ℝ)
    (g : ((Fin 4 × Fin J) → ℝ) → ((Fin 4 × Fin J) → ℝ))
    (hinitial : ∀ q ∈ U, x q 0 = x0) (hg : g x0 = 0)
    (K : ℝ → ((Fin 4 × Fin J) → ℝ) →L[ℝ] ((Fin 4 × Fin J) → ℝ))
    (hK : ∀ t ∈ Icc 0 T,
      K t = fderiv ℝ (fun w => h (x p t) w p t) (v p t))
    (hKContinuous : ContinuousOn K (Icc 0 T))
    (hKDerivative : ∀ t ∈ Ioo 0 T, HasDerivAt K (deriv K t) t)
    (hKDerivativeContinuous : ContinuousOn (deriv K) (Icc 0 T))
    (lambda : ℝ → ((Fin 4 × Fin J) → ℝ) →L[ℝ] ℝ)
    (hlambdaContinuous : ContinuousOn lambda (Icc 0 T))
    (hlambdaDerivative : ∀ t ∈ Ioo 0 T, HasDerivAt lambda (deriv lambda t) t)
    (hlambdaDerivativeContinuous : ContinuousOn (deriv lambda) (Icc 0 T))
    (hadjoint : ∀ t ∈ Ioo 0 T,
      (deriv lambda t).comp (K t) =
        (lambda t).comp (fderiv ℝ (fun y => h y (v p t) p t) (x p t) - deriv K t) +
          fderiv ℝ (fun y => R0 y t) (x p t))
    (hterminal : lambda T = 0)
    (hgradientIntegrable : IntervalIntegrable
      (fun t => (lambda t).comp (fderiv ℝ (fun q => h (x p t) (v p t) q t) p))
      volume 0 T) :
    HasFDerivAt (fun q => ∫ t in 0..T, R0 (x q t) t)
      (∫ t in 0..T, (lambda t).comp
        (fderiv ℝ (fun q => h (x p t) (v p t) q t) p)) p
    := by
  have _ := hR0Formula
  have _ := hvSensitivityContinuous
  have _ := hvelocity
  have _ := hg
  have _ := hKDerivativeContinuous
  have _ := hlambdaDerivativeContinuous
  let S := fun t => fderiv ℝ (fun q => x q t) p
  let A := fun t => fderiv ℝ (fun y => R0 y t) (x p t)
  let D := fun t => (A t).comp (S t)
  let G := fun t => (lambda t).comp (fderiv ℝ (fun q => h (x p t) (v p t) q t) p)
  have hz : ContinuousOn
      (fun z : (Fin m → ℝ) × ℝ => (x z.1 z.2, z.2)) (U ×ˢ Icc 0 T) :=
    hxContinuous.prodMk continuousOn_snd
  have hzmem : MapsTo (fun z : (Fin m → ℝ) × ℝ => (x z.1 z.2, z.2))
      (U ×ˢ Icc 0 T) (univ ×ˢ Icc 0 T) := fun z hz => ⟨mem_univ _, hz.2⟩
  have hR := hR0Continuous.comp hz hzmem
  have hDjoint := (hR0GradientContinuous.comp hz hzmem).clm_comp hxSensitivityContinuous
  have hchain : ∀ q ∈ U, ∀ t ∈ Icc 0 T,
      fderiv ℝ (fun r => R0 (x r t) t) q =
        (fderiv ℝ (fun y => R0 y t) (x q t)).comp (fderiv ℝ (fun r => x r t) q) := by
    intro q hq t ht
    simpa [Function.comp_def] using
      (((hR0Smooth t ht).differentiable (by simp)) (x q t)).hasFDerivAt.comp q
        (hxDifferentiable q hq t ht).hasFDerivAt |>.fderiv
  have hobj : HasFDerivAt (fun q => ∫ t in 0..T, R0 (x q t) t)
      (∫ t in 0..T, D t) p := by
    have hd := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
      (𝕜 := ℝ) (μ := volume) (f := fun q t => R0 (x q t) t)
      (a := 0) (b := T) (hU.mem_nhds hp) ?_ ?_ ?_
    · convert hd using 1
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hT] at ht
      exact (hchain p hp t ht).symm
    · simpa only [uIcc_of_le hT, Function.comp_def, Function.uncurry_def] using hR
    · intro t ht q hq
      rw [uIcc_of_le hT] at ht
      exact (((hR0Smooth t ht).differentiable (by simp)) (x q t)).comp q
        (hxDifferentiable q hq t ht) |>.differentiableWithinAt
    · rw [uIcc_of_le hT]
      exact hDjoint.congr fun z hz => (hchain z.1 hz.1 z.2 hz.2)
  have hS : ContinuousOn S (Icc 0 T) :=
    hxSensitivityContinuous.comp (continuousOn_const.prodMk continuousOn_id)
      (fun t ht => ⟨hp, ht⟩)
  have hD : ContinuousOn D (Icc 0 T) :=
    hDjoint.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hp, ht⟩)
  have hDi : IntervalIntegrable D volume 0 T :=
    hD.intervalIntegrable_of_Icc hT
  have hSzero : S 0 = 0 := by
    have hi : HasFDerivAt (fun q => x q 0) 0 p :=
      (hasFDerivAt_const (𝕜 := ℝ) x0 p).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hU.mem_nhds hp) hinitial)
    exact hi.fderiv
  have heq : (∫ t in 0..T, D t) = ∫ t in 0..T, G t := by
    ext dp
    rw [ContinuousLinearMap.intervalIntegral_apply hDi,
      ContinuousLinearMap.intervalIntegral_apply hgradientIntegrable]
    let B := fun t => lambda t (K t (S t dp))
    have hB : ContinuousOn B (Icc 0 T) :=
      hlambdaContinuous.clm_apply
        (hKContinuous.clm_apply (hS.clm_apply continuousOn_const))
    have hDpi : IntervalIntegrable (fun t => D t dp) volume 0 T :=
      intervalIntegrable_iff.mpr
        ((ContinuousLinearMap.apply ℝ ℝ dp).integrable_comp hDi.def')
    have hGpi : IntervalIntegrable (fun t => G t dp) volume 0 T :=
      intervalIntegrable_iff.mpr
        ((ContinuousLinearMap.apply ℝ ℝ dp).integrable_comp hgradientIntegrable.def')
    have hBi : IntervalIntegrable (fun t => D t dp - G t dp) volume 0 T :=
      hDpi.sub hGpi
    have hBd : ∀ t ∈ Ioo 0 T, HasDerivAt B (D t dp - G t dp) t := by
      intro t ht
      have htc : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
      have hsens := residual_sensitivity
        (fun y w q => h y w q t) (fun q => x q t) (fun q => v q t) p
        (((hh t htc).differentiable (by simp)) (x p t, v p t, p))
        (hxDifferentiable p hp t htc) (hvDifferentiable t htc)
        (Filter.eventuallyEq_of_mem (hU.mem_nhds hp) (fun q hq => hforward q hq t htc)) dp
      rw [← hK t htc] at hsens
      have ha := congrArg (fun f => f (S t dp)) (hadjoint t ht)
      have hl := congrArg (lambda t) hsens
      simp only [map_add, map_zero] at hl
      simp only [ContinuousLinearMap.comp_apply, add_apply,
        sub_apply, map_sub] at ha
      have hb := (hlambdaDerivative t ht).clm_apply
        ((hKDerivative t ht).clm_apply (hmixed dp t ht))
      convert hb using 1
      dsimp [D, G, A, S, B] at ha hl ⊢
      simp only [map_add]
      linarith only [ha, hl]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hB hBd hBi
    have hBzero : B T - B 0 = 0 := by simp [B, hterminal, hSzero]
    rw [hBzero, intervalIntegral.integral_sub
      hDpi hGpi] at hftc
    exact sub_eq_zero.mp hftc
  exact heq ▸ hobj

end Domains.Biology
