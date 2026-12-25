/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.EinsteinViscosityComplete
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

open Filter Laplacian Matrix MeasureTheory Metric Real Set Topology
open scoped ContDiff

namespace DomainsTest.Physics.EinsteinViscosityComplete

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private def shearE : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, -1, 0]

private lemma shearE_isSymm : shearE.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shearE, Matrix.diagonal]

private lemma shearE_trace : shearE.trace = 0 := by
  simp [shearE, Matrix.trace, Matrix.diag, Fin.sum_univ_three]

private lemma shearE_ne_zero : shearE ≠ 0 := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [shearE, Matrix.diagonal] at h00

/-- Positive nonzero test: for `η = 1`, `a = 1`, `E = diag(1, -1, 0)`, and `ν = 3 / (4 π)`
(so volume fraction `φ = 1`), Einstein's theorem yields a unique Stokes solution with
`U = 0`, `W = 0`, stresslet `(20 π / 3) • E`, and effective viscosity `η_eff = 7 / 2`. -/
theorem test_einstein_effective_viscosity_positive :
    let E := shearE
    let K : Set E3 := {x | (1 : ℝ) ≤ ‖x‖}
    let σ₁ : Measure (sphere (0 : E3) 1) := (volume : Measure E3).toSphere
    let stress : (E3 → E3) → (E3 → ℝ) → E3 → Matrix (Fin 3) (Fin 3) ℝ :=
      fun u p x => -(p x) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        (1 : ℝ) • (Matrix.of fun i j => fderivWithin ℝ u K x (EuclideanSpace.single j 1) i +
          fderivWithin ℝ u K x (EuclideanSpace.single i 1) j)
    let traction : (E3 → E3) → (E3 → ℝ) → sphere (0 : E3) 1 → Fin 3 → ℝ :=
      fun u p θ => stress u p ((1 : ℝ) • (↑θ : E3)) *ᵥ ((↑θ : E3) : Fin 3 → ℝ)
    let stresslet : (E3 → E3) → (E3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun u p =>
      Matrix.of fun i j => (1 : ℝ) ^ 2 * ∫ θ, (let x : Fin 3 → ℝ :=
          (1 : ℝ) • ((↑θ : E3) : Fin 3 → ℝ)
        (x i * traction u p θ j + traction u p θ i * x j) / 2 -
          (x ⬝ᵥ traction u p θ) / 3 * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) ∂σ₁
    ∃ u p,
      stresslet u p = (20 * π / 3) • E ∧
      ∀ (η_eff : ℝ) (Sdev : Matrix (Fin 3) (Fin 3) ℝ),
        Sdev = (2 * η_eff) • E →
        Sdev = (2 : ℝ) • E + (3 / (4 * π)) • stresslet u p →
        η_eff = 7 / 2 := by
  have hmain := WantedExt.Physics.einstein_effective_viscosity (η := 1) (a := 1)
    (by norm_num) (by norm_num) shearE shearE_isSymm shearE_trace
  obtain ⟨⟨u, p, hsol⟩, _, hprop⟩ := hmain
  obtain ⟨_, hS, hclosure⟩ := hprop u p hsol
  refine ⟨u, p, ?_, ?_⟩
  · simpa using hS
  · intro η_eff Sdev hS1 hS2
    have hν : (0 : ℝ) ≤ 3 / (4 * π) := by positivity
    have hres := hclosure shearE_ne_zero (3 / (4 * π)) hν η_eff Sdev hS1 (by simpa using hS2)
    have hpi : π ≠ 0 := Real.pi_ne_zero
    have hφ : 4 / 3 * π * (1 : ℝ) ^ 3 * (3 / (4 * π)) = 1 := by field_simp [hpi]
    rw [hφ] at hres
    linarith

/-- Genuine negative boundary test: dropping ONLY the viscosity positivity hypothesis `0 < η`
(setting `η = 0`, while keeping `a = 1 > 0`, `E = diag(1, -1, 0)` symmetric and trace-free)
breaks uniqueness of exterior Stokes solutions on `K = {x | 1 ≤ ‖x‖}`: adding the smooth
divergence-free swirl `v(x) = (‖x‖⁻³ - ‖x‖⁻⁴) (0, -x₂, x₁)` produces a second distinct
solution `(u₁ + v, 0)` alongside `(u₁, 0)`. -/
theorem test_einstein_viscosity_negative_zero_viscosity :
    let η : ℝ := 0
    let a : ℝ := 1
    let E := shearE
    let K : Set E3 := {x | a ≤ ‖x‖}
    let Ω : Set E3 := {x | a < ‖x‖}
    let σ₁ : Measure (sphere (0 : E3) 1) := (volume : Measure E3).toSphere
    let stress : (E3 → E3) → (E3 → ℝ) → E3 → Matrix (Fin 3) (Fin 3) ℝ :=
      fun u p x => -(p x) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        η • (Matrix.of fun i j => fderivWithin ℝ u K x (EuclideanSpace.single j 1) i +
          fderivWithin ℝ u K x (EuclideanSpace.single i 1) j)
    let traction : (E3 → E3) → (E3 → ℝ) → sphere (0 : E3) 1 → Fin 3 → ℝ :=
      fun u p θ => stress u p (a • (↑θ : E3)) *ᵥ ((↑θ : E3) : Fin 3 → ℝ)
    let IsSol : (E3 → E3) → (E3 → ℝ) → Prop := fun u p =>
      ContDiffOn ℝ ∞ u K ∧ ContDiffOn ℝ ∞ p K ∧
        (∀ x ∈ Ω, η • Δ u x = gradient p x ∧
          ∑ i, fderiv ℝ u x (EuclideanSpace.single i 1) i = 0) ∧
        (∃ U W : Fin 3 → ℝ, ∀ x : E3, ‖x‖ = a →
          (u x : Fin 3 → ℝ) = U + W ⨯₃ (x : Fin 3 → ℝ)) ∧
        Tendsto (fun x => u x - toEuclideanLin E x) (cocompact _) (𝓝 0) ∧
        Tendsto p (cocompact _) (𝓝 0) ∧
        a ^ 2 • ∫ θ, traction u p θ ∂σ₁ = 0 ∧
        a ^ 2 • ∫ θ, ((a • ((↑θ : E3) : Fin 3 → ℝ)) ⨯₃ traction u p θ) ∂σ₁ = 0
    ¬ (∀ u p u' p', IsSol u p → IsSol u' p' → EqOn u u' K ∧ EqOn p p' K) := by
  intro η a E K Ω σ₁ stress traction IsSol hUniq
  -- Obtain a valid base velocity `u₁` from the `η = 1, a = 1` solution
  obtain ⟨⟨u₁, _, hu₁_c, _, hu₁_st, hu₁_rg, hu₁_inf, _, _, _⟩, _, _⟩ :=
    WantedExt.Physics.einstein_effective_viscosity (η := 1) (a := 1)
      (by norm_num) (by norm_num) shearE shearE_isSymm shearE_trace
  -- Helper: any smooth `u` with `div u = 0`, rigid on `‖x‖ = 1`, `u - E x → 0`
  -- solves the `η = 0` system with `p = 0`
  have hmkSol : ∀ u : E3 → E3, ContDiffOn ℝ ∞ u K →
      (∀ x ∈ Ω, ∑ i, fderiv ℝ u x (EuclideanSpace.single i 1) i = 0) →
      (∃ U W : Fin 3 → ℝ, ∀ x : E3, ‖x‖ = a → (u x : Fin 3 → ℝ) = U + W ⨯₃ (x : Fin 3 → ℝ)) →
      Tendsto (fun x => u x - toEuclideanLin E x) (cocompact _) (𝓝 0) →
      IsSol u (fun _ => 0) := fun u hu_c hdiv hrg hinf => by
    have hgrad0 : ∀ x : E3, gradient (fun _ : E3 => (0 : ℝ)) x = 0 := fun x => by
      simp [gradient]
    have htrac0 : ∀ θ : sphere (0 : E3) 1, traction u (fun _ => 0) θ = 0 := fun θ => by
      simp [traction, stress, η]
    refine ⟨hu_c, contDiffOn_const, fun x hx => ⟨by simp [η, hgrad0], hdiv x hx⟩, hrg, hinf,
      tendsto_const_nhds, ?_, ?_⟩
    · simp [htrac0]
    · simp [htrac0]
  have hsol₁ : IsSol u₁ (fun _ => 0) :=
    hmkSol u₁ hu₁_c (fun x hx => (hu₁_st x hx).2) hu₁_rg hu₁_inf
  -- Swirl perturbation `v(x) = (1/‖x‖³ - 1/‖x‖⁴) • (0, -x₂, x₁)`
  let sw : E3 → E3 := fun x =>
    WithLp.toLp 2 ![0, -x 2, x 1]
  let f : E3 → ℝ := fun x => 1 / ‖x‖ ^ 3 - 1 / ‖x‖ ^ 4
  let v : E3 → E3 := fun x => f x • sw x
  have hsw_c : ContDiff ℝ ∞ sw := by
    let eL : (Fin 3 → ℝ) ≃L[ℝ] E3 :=
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearEquiv
    have hcomp : sw = fun x => eL ![0, -x 2, x 1] := rfl
    rw [hcomp]
    refine eL.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact contDiff_const
    · exact ((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff).neg
    · exact (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).contDiff
  have hf_c : ContDiffOn ℝ ∞ f K := fun x hx => by
    have hxne : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < a) hx)
    have h3 : ContDiffAt ℝ ∞ (fun y : E3 => (1 : ℝ) / ‖y‖ ^ 3) x :=
      contDiffAt_const.div ((contDiffAt_id.norm ℝ hxne).pow 3)
        (pow_ne_zero 3 (norm_ne_zero_iff.mpr hxne))
    have h4 : ContDiffAt ℝ ∞ (fun y : E3 => (1 : ℝ) / ‖y‖ ^ 4) x :=
      contDiffAt_const.div ((contDiffAt_id.norm ℝ hxne).pow 4)
        (pow_ne_zero 4 (norm_ne_zero_iff.mpr hxne))
    exact (h3.sub h4).contDiffWithinAt
  have hv_c : ContDiffOn ℝ ∞ v K := hf_c.smul hsw_c.contDiffOn
  have hv_div : ∀ x ∈ Ω, ∑ i, fderiv ℝ v x (EuclideanSpace.single i 1) i = 0 := by
    intro x hx
    have hxpos : 0 < ‖x‖ := lt_trans (by norm_num : (0 : ℝ) < a) hx
    have hxne : x ≠ 0 := norm_pos_iff.mp hxpos
    have hnorm_fd : HasFDerivAt (fun y : E3 => ‖y‖) ((‖x‖⁻¹) • innerSL ℝ x) x := by
      have hsq : HasFDerivAt (fun y : E3 => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
        have h := ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).congr_of_eventuallyEq
          (f₁ := fun y : E3 => ‖y‖ ^ 2)
          (Eventually.of_forall fun y => (real_inner_self_eq_norm_sq y).symm)
        convert h using 1
        ext y
        simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply,
          real_inner_comm y x, id_eq, smul_eq_mul]
        ring
      have hsqrt := ((Real.hasDerivAt_sqrt (pow_pos hxpos 2).ne').comp_hasFDerivAt x
        hsq).congr_of_eventuallyEq (f₁ := fun y : E3 => ‖y‖)
        (Eventually.of_forall fun y => (Real.sqrt_sq (norm_nonneg y)).symm)
      convert hsqrt using 1
      ext y
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
      rw [Real.sqrt_sq hxpos.le]
      field_simp [hxpos.ne']
    have hf_fd : HasFDerivAt f
        (((-3 / ‖x‖ ^ 4 + 4 / ‖x‖ ^ 5) * ‖x‖⁻¹) • innerSL ℝ x) x := by
      have h3 : HasFDerivAt (fun y : E3 => (1 : ℝ) / ‖y‖ ^ 3)
          ((-3 / ‖x‖ ^ 4 * ‖x‖⁻¹) • innerSL ℝ x) x := by
        have h := (((hasDerivAt_pow 3 ‖x‖).inv (pow_ne_zero 3 hxpos.ne')).comp_hasFDerivAt x
          hnorm_fd).congr_of_eventuallyEq (f₁ := fun y : E3 => (1 : ℝ) / ‖y‖ ^ 3)
          (Eventually.of_forall fun y => by simp [one_div])
        convert h using 1
        ext y
        simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
        field_simp [hxpos.ne']; ring
      have h4 : HasFDerivAt (fun y : E3 => (1 : ℝ) / ‖y‖ ^ 4)
          ((-4 / ‖x‖ ^ 5 * ‖x‖⁻¹) • innerSL ℝ x) x := by
        have h := (((hasDerivAt_pow 4 ‖x‖).inv (pow_ne_zero 4 hxpos.ne')).comp_hasFDerivAt x
          hnorm_fd).congr_of_eventuallyEq (f₁ := fun y : E3 => (1 : ℝ) / ‖y‖ ^ 4)
          (Eventually.of_forall fun y => by simp [one_div])
        convert h using 1
        ext y
        simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
        field_simp [hxpos.ne']; ring
      convert h3.sub h4 using 1
      ext y
      simp only [sub_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
      ring
    have hsw_fd : HasFDerivAt sw (fderiv ℝ sw x) x :=
      (hsw_c.differentiable (by decide) x).hasFDerivAt
    have hsw_lin : ∀ y : E3, fderiv ℝ sw x y = sw y := by
      intro y
      let L : E3 →L[ℝ] E3 :=
        (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun i : Fin 3 => match i with
            | 0 => 0
            | 1 => -(EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ)
            | 2 => (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ))
      have hL : sw = L := by
        ext z i
        fin_cases i <;> simp [sw, L]
      rw [hL, L.fderiv]
    have hv_fd : HasFDerivAt v
        (f x • fderiv ℝ sw x +
          (((-3 / ‖x‖ ^ 4 + 4 / ‖x‖ ^ 5) * ‖x‖⁻¹) • innerSL ℝ x).smulRight (sw x)) x :=
      hf_fd.smul hsw_fd
    rw [hv_fd.fderiv]
    have hinner : ∀ i : Fin 3, inner ℝ x (EuclideanSpace.single i (1 : ℝ)) = x i := fun i => by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, EuclideanSpace.single,
        PiLp.single_apply]
    simp only [Fin.sum_univ_three, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hinner, hsw_lin,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sw, EuclideanSpace.single, PiLp.single_apply]
    norm_num
    ring
  have hv_sph : ∀ x : E3, ‖x‖ = a → v x = 0 := fun x hx => by
    simp [v, f, hx, a]
  have hv_inf : Tendsto v (cocompact E3) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hbig : ∀ᶠ x : E3 in cocompact E3, max 1 (2 / ε) < ‖x‖ := by
      have hc : IsCompact (closedBall (0 : E3) (max 1 (2 / ε))) := isCompact_closedBall _ _
      filter_upwards [Filter.mem_cocompact.mpr ⟨_, hc, fun x hx => hx⟩] with x hx
      rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
      exact hx
    filter_upwards [hbig] with x hx
    have hx1 : 1 < ‖x‖ := lt_of_le_of_lt (le_max_left _ _) hx
    have hxε : 2 / ε < ‖x‖ := lt_of_le_of_lt (le_max_right _ _) hx
    have hxpos : 0 < ‖x‖ := by linarith
    have hsw_le : ‖sw x‖ ≤ ‖x‖ := by
      have hsq : ‖sw x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, sw, Real.norm_eq_abs, sq_abs]
        norm_num
        nlinarith [sq_nonneg (x 0)]
      nlinarith [norm_nonneg (sw x), norm_nonneg x]
    have hf_le : |f x| ≤ 2 / ‖x‖ ^ 3 := by
      dsimp only [f]
      have h4le : 1 / ‖x‖ ^ 4 ≤ 1 / ‖x‖ ^ 3 := by
        rw [div_le_div_iff₀ (pow_pos hxpos 4) (pow_pos hxpos 3)]
        have hpow : ‖x‖ ^ 4 = ‖x‖ ^ 3 * ‖x‖ := by ring
        nlinarith [pow_pos hxpos 3]
      have hdiff_nn : 0 ≤ 1 / ‖x‖ ^ 3 - 1 / ‖x‖ ^ 4 := sub_nonneg.mpr h4le
      rw [abs_of_nonneg hdiff_nn]
      have h3pos : 0 < 1 / ‖x‖ ^ 3 := by positivity
      have h4pos : 0 < 1 / ‖x‖ ^ 4 := by positivity
      have h2eq : 2 / ‖x‖ ^ 3 = 2 * (1 / ‖x‖ ^ 3) := by ring
      linarith
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs]
    have h1 : |f x| * ‖sw x‖ ≤ 2 / ‖x‖ ^ 2 := by
      calc |f x| * ‖sw x‖ ≤ (2 / ‖x‖ ^ 3) * ‖x‖ :=
            mul_le_mul hf_le hsw_le (norm_nonneg _) (by positivity)
        _ = 2 / ‖x‖ ^ 2 := by field_simp [hxpos.ne']
    have h2 : 2 / ‖x‖ ^ 2 < ε := by
      have h21 : 2 / ‖x‖ < ε := (div_lt_iff₀ hxpos).mpr (by
        have := (div_lt_iff₀ hε).mp hxε; linarith)
      have hle : 2 / ‖x‖ ^ 2 ≤ 2 / ‖x‖ := by
        rw [div_le_div_iff₀ (pow_pos hxpos 2) hxpos]
        nlinarith
      linarith
    linarith
  have hsol₂ : IsSol (fun x => u₁ x + v x) (fun _ => 0) := by
    refine hmkSol (fun x => u₁ x + v x) (hu₁_c.add hv_c) ?_ ?_ ?_
    · intro x hx
      have hu1_d : DifferentiableAt ℝ u₁ x :=
        ((hu₁_c.mono (t := Ω) fun y hy => show a ≤ ‖y‖ from le_of_lt hy).contDiffAt
          ((isOpen_lt continuous_const continuous_norm).mem_nhds hx)).differentiableAt (by decide)
      have hv_d : DifferentiableAt ℝ v x :=
        ((hv_c.mono (t := Ω) fun y hy => show a ≤ ‖y‖ from le_of_lt hy).contDiffAt
          ((isOpen_lt continuous_const continuous_norm).mem_nhds hx)).differentiableAt (by decide)
      rw [fderiv_fun_add hu1_d hv_d]
      simp only [add_apply, PiLp.add_apply, Finset.sum_add_distrib,
        (hu₁_st x hx).2, hv_div x hx, add_zero]
    · obtain ⟨U, W, hUW⟩ := hu₁_rg
      refine ⟨U, W, fun x hx => ?_⟩
      rw [hv_sph x hx, add_zero]
      exact hUW x hx
    · have hadd : Tendsto (fun x => (u₁ x - toEuclideanLin E x) + v x) (cocompact E3) (𝓝 (0 + 0)) :=
        hu₁_inf.add hv_inf
      rw [add_zero] at hadd
      refine hadd.congr fun x => by abel
  have heq := (hUniq u₁ (fun _ => 0) (fun x => u₁ x + v x) (fun _ => 0) hsol₁ hsol₂).1
  let x₀ : E3 := WithLp.toLp 2 ![0, 2, 0]
  have hx₀_norm : ‖x₀‖ = 2 := by
    have hsq : ‖x₀‖ ^ 2 = 4 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, x₀]
      norm_num
    nlinarith [norm_nonneg x₀]
  have hx₀K : x₀ ∈ K := by change a ≤ ‖x₀‖; rw [hx₀_norm]; norm_num [a]
  have hval := heq hx₀K
  have hv0 : v x₀ = 0 := by
    have := congr_arg (fun z : E3 => z - u₁ x₀) hval
    simpa using this.symm
  have hv2 := congr_arg (fun z : E3 => z 2) hv0
  simp only [v, f, sw, hx₀_norm, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, x₀] at hv2
  norm_num at hv2

end DomainsTest.Physics.EinsteinViscosityComplete
