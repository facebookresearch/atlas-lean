/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.SeveralVariables.Analytic
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section

open Filter Metric Set Topology
open scoped ContDiff Nat

namespace MathlibExtTest.SeveralComplexVariables

open MathlibExt.SeveralComplexVariables

/-! A holomorphic function on an open subset of `ℂ²` that is not entire is analytic at the
origin. -/

example : AnalyticAt ℂ (fun z : Fin 2 → ℂ => (1 - z 0 * z 1)⁻¹) 0 := by
  let U : Set (Fin 2 → ℂ) := {z | 1 - z 0 * z 1 ≠ 0}
  have hU : IsOpen U :=
    isOpen_ne_fun (continuous_const.sub ((continuous_apply 0).mul (continuous_apply 1)))
      continuous_const
  have hd : DifferentiableOn ℂ (fun z : Fin 2 → ℂ => (1 - z 0 * z 1)⁻¹) U := by
    intro z hz
    have h1 : DifferentiableAt ℂ (fun z : Fin 2 → ℂ => 1 - z 0 * z 1) z := by fun_prop
    exact (h1.inv (𝕜 := ℂ) hz).differentiableWithinAt
  exact analyticAt_of_differentiableOn hU hd (by simp [U])

/-! Complex differentiability on a closed ball, a neighbourhood that is not open, is enough for
analyticity at its centre. -/

example {n : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (closedBall 0 1)) :
    AnalyticAt ℂ f 0 :=
  analyticAt_of_differentiableOn_of_mem_nhds hf (closedBall_mem_nhds 0 one_pos)

/-! The identity theorem in several variables: a holomorphic function on a connected open set
that vanishes near one point vanishes everywhere. It follows from analyticity and Mathlib's
uniqueness theorem for analytic functions. -/

example {n : ℕ} {f : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hconn : IsPreconnected U) (hf : DifferentiableOn ℂ f U) {z₀ : Fin n → ℂ} (hz₀ : z₀ ∈ U)
    (h : f =ᶠ[𝓝 z₀] 0) : EqOn f 0 U :=
  (analyticOnNhd_of_differentiableOn hU hf).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hconn hz₀ h

/-! The domain may be any finite-dimensional complex normed space, and the codomain any complex
Banach space; analyticity and differentiability agree on open sets, and such maps are `C^ω`. -/

example {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {f : E → F} {s : Set E}
    (hs : IsOpen s) : AnalyticOnNhd ℂ f s ↔ DifferentiableOn ℂ f s :=
  analyticOnNhd_iff_differentiableOn_of_finiteDimensional hs

example {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {f : E → F} {s : Set E}
    (hs : IsOpen s) (hf : DifferentiableOn ℂ f s) : ContDiffOn ℂ ω f s :=
  contDiffOn_of_differentiableOn_of_isOpen hs hf

/-! The Taylor series at `0` of a function holomorphic on the ball of radius `2` converges to it
on the ball of radius `1 / e`. -/

example {n : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (ball 0 2)) :
    HasFPowerSeriesOnBall f (fun k => (k ! : ℂ)⁻¹ • iteratedFDeriv ℂ k f 0) 0
      (ENNReal.ofReal (1 / Real.exp 1)) :=
  hasFPowerSeriesOnBall_of_differentiableOn isOpen_ball hf one_pos
    (closedBall_subset_ball (by norm_num))

/-! A Cauchy estimate on a ball: if `‖f‖ ≤ 1` on the closed unit ball around `x`, inside an open
set where `f` is holomorphic, then the second derivative at `x` has norm at most `4`. -/

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E → ℂ} {s : Set E} (hs : IsOpen s) (hf : DifferentiableOn ℂ f s) {x : E}
    (hsub : closedBall x 1 ⊆ s) (hM : ∀ y ∈ closedBall x 1, ‖f y‖ ≤ 1) :
    ‖iteratedFDeriv ℂ 2 f x‖ ≤ 4 := by
  have h := norm_iteratedFDeriv_le_of_forall_mem_closedBall_norm_le hs hf one_pos hsub hM 2
  norm_num at h
  exact h

/-! The mixed polydisc estimate for equal radii `R`: `‖D^k f(x)(v₁, …, vₖ)‖ ≤ M kᵏ ∏ⱼ (‖vⱼ‖ / R)`,
that is, `M kᵏ R⁻ᵏ ∏ⱼ ‖vⱼ‖`. -/

example {n : ℕ} {f : (Fin n → ℂ) → ℂ} {s : Set (Fin n → ℂ)} (hs : IsOpen s)
    (hf : DifferentiableOn ℂ f s) {x : Fin n → ℂ} {R M : ℝ} (hR : 0 < R)
    (hsub : univ.pi (fun i => closedBall (x i) R) ⊆ s)
    (hM : ∀ z ∈ univ.pi (fun i => closedBall (x i) R), ‖f z‖ ≤ M) (k : ℕ)
    (v : Fin k → Fin n → ℂ) :
    ‖iteratedFDeriv ℂ k f x v‖ ≤ M * k ^ k * ∏ j, (R⁻¹ * ‖v j‖) := by
  have h := norm_iteratedFDeriv_apply_le_of_polydisc (r := fun _ => R) hs hf (fun _ => hR)
    hsub hM k v
  have he : ∀ j, ‖(fun i => (R : ℂ)⁻¹ * v j i : Fin n → ℂ)‖ = R⁻¹ * ‖v j‖ := fun j => by
    have hv : (fun i => (R : ℂ)⁻¹ * v j i : Fin n → ℂ) = (R : ℂ)⁻¹ • v j := rfl
    rw [hv, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le]
  simpa only [he] using h

/-! Liouville's theorem for the derivative: a bounded holomorphic map on `ℂⁿ` has zero
derivative, by letting the radius in the first-order Cauchy estimate tend to infinity. -/

example {n : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : Differentiable ℂ f) {M : ℝ}
    (hM : ∀ z, ‖f z‖ ≤ M) (x : Fin n → ℂ) : fderiv ℂ f x = 0 := by
  have hle : ∀ R : ℝ, 0 < R → ‖fderiv ℂ f x‖ ≤ M / R := fun R hR =>
    norm_fderiv_le_of_forall_mem_closedBall_norm_le hR (fun y _ => hf y) (fun y _ => hM y)
  have hlim : Tendsto (fun R : ℝ => M / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h0 : ‖fderiv ℂ f x‖ ≤ 0 :=
    ge_of_tendsto hlim (eventually_gt_atTop 0 |>.mono hle)
  exact norm_le_zero_iff.1 h0

/-! If `f` is holomorphic on an open set containing the closed polydisc of polyradius `(1, 2)`
about `x` in `ℂ²`, and `‖f‖ ≤ M` on it, then `‖D^k f(x)((1, 2), …, (1, 2))‖ ≤ k! M`. -/

example {f : (Fin 2 → ℂ) → ℂ} {s : Set (Fin 2 → ℂ)} (hs : IsOpen s)
    (hf : DifferentiableOn ℂ f s) {x : Fin 2 → ℂ} {M : ℝ}
    (hsub : univ.pi (fun i => closedBall (x i) (![1, 2] i)) ⊆ s)
    (hM : ∀ z ∈ univ.pi (fun i => closedBall (x i) (![1, 2] i)), ‖f z‖ ≤ M) (k : ℕ) :
    ‖iteratedFDeriv ℂ k f x fun _ => ![1, 2]‖ ≤ k ! * M :=
  norm_iteratedFDeriv_apply_diag_le_of_polydisc hs hf hsub hM
    (fun i => by fin_cases i <;> simp) k

/-! For a holomorphic map, the iterated derivatives at `0` of its restriction to a complex line
are the diagonal values of the iterated Fréchet derivatives. -/

example {n : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : Differentiable ℂ f) (x y : Fin n → ℂ) (k : ℕ) :
    iteratedDeriv k (fun t : ℂ => f (x + t • y)) 0 = iteratedFDeriv ℂ k f x fun _ => y :=
  iteratedDeriv_comp_line isOpen_univ hf.differentiableOn (mem_univ x) y k

end MathlibExtTest.SeveralComplexVariables
