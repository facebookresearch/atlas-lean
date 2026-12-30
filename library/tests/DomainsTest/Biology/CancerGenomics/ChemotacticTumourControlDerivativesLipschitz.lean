/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ChemotacticSecondVariation.Separation
import Domains.Biology.CancerGenomics.ChemotacticTumourControlDerivativesLipschitz
import DomainsTest.Biology.CancerGenomics.ChemotacticTumourControl
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Tests for the Lipschitz estimates of the tumour linearized and bilinearized states

* All hypotheses of `derivatives_lipschitz` hold together, with positive left-hand sides in both
  estimates, for the model `witness` of
  `DomainsTest.Biology.CancerGenomics.ChemotacticTumourControl` and polynomials in time alone.
* For every model satisfying `Model.Assumptions`, the estimates with `u = u'` give uniqueness of the
  linearized and of the bilinearized solutions at a state for a bounded control.
-/

open MeasureTheory Set
open scoped ContDiff
open Domains.Biology.CancerGenomics.ChemotacticTumourControl
open MathlibExt.Analysis.PDE.NeumannCylinder
open DomainsTest.Biology.CancerGenomics.ChemotacticTumourControl
open WantedExt.Biology.CancerGenomics.ChemotacticTumourControlWanted

namespace DomainsTest.Biology.CancerGenomics.ChemotacticTumourControlDerivativesLipschitz

/-! ### Functions of time on the cylinder of the witness -/

/-- `g` is continuously differentiable and vanishes at `0`. -/
private def Curve (g : ℝ → ℝ) : Prop := ContDiff ℝ 1 g ∧ g 0 = 0

private theorem Curve.neg {g : ℝ → ℝ} (h : Curve g) : Curve fun t => -g t :=
  ⟨h.1.neg, by simp [h.2]⟩

private theorem time_memLp {g : ℝ → ℝ} (hg : Continuous g) :
    MemLp (fun z : SpaceTime => g z.2) ⊤ (volume.restrict witness.Q) :=
  Model.phase_bounded witness_assumptions (hg.comp continuous_snd).continuousOn

/-- As a function on the cylinder, a curve has its derivative as weak time derivative and initial
value `0`. -/
private theorem Curve.time {g : ℝ → ℝ} (h : Curve g) :
    HasWeakTimeDerivInitial witness.Ω witness.T (fun z => g z.2) (fun z => deriv g z.2) 0 := by
  have := witness_isFiniteMeasure
  have hg := h.1.continuous
  have hg' := h.1.continuous_deriv le_rfl
  refine ⟨(time_memLp hg).mono_exponent le_top, (time_memLp hg').mono_exponent le_top,
    MemLp.zero, fun ψ hψ => ?_⟩
  have c1 : Continuous fun z : SpaceTime => fderiv ℝ ψ z (0, 1) :=
    (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have i1 : Integrable fun z : SpaceTime => g z.2 * fderiv ℝ ψ z (0, 1) :=
    ((hg.comp continuous_snd).mul c1).integrable_of_hasCompactSupport
      ((hψ.2.1.fderiv_apply ℝ _).mul_left)
  have i2 : Integrable fun z : SpaceTime => deriv g z.2 * ψ z :=
    ((hg'.comp continuous_snd).mul hψ.1.continuous).integrable_of_hasCompactSupport
      hψ.2.1.mul_left
  simp only [Pi.zero_apply, zero_mul, integral_zero, neg_zero]
  rw [← integral_add i1.integrableOn i2.integrableOn, cylinder, Measure.volume_eq_prod,
    setIntegral_prod _ (by rw [← Measure.volume_eq_prod]; exact (i1.add i2).integrableOn)]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
  have hd (t : ℝ) : HasDerivAt (fun t => g t * ψ (x, t))
      (g t * fderiv ℝ ψ (x, t) (0, 1) + deriv g t * ψ (x, t)) t := by
    have h1 : HasDerivAt (fun t => ψ (x, t)) (fderiv ℝ ψ (x, t) (0, 1)) t :=
      (hψ.1.differentiable (by simp) (x, t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))
    rw [add_comm]
    exact (h.1.differentiable one_ne_zero t).hasDerivAt.mul h1
  have hT : ψ (x, witness.T) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => lt_irrefl _ (hψ.2.2 h).2
  have hc : Continuous fun t : ℝ => g t * fderiv ℝ ψ (x, t) (0, 1) + deriv g t * ψ (x, t) :=
    (hg.mul (c1.comp (by fun_prop))).add (hg'.mul (hψ.1.continuous.comp (by fun_prop)))
  change ∫ t in Ioo 0 witness.T, (g t * fderiv ℝ ψ (x, t) (0, 1) + deriv g t * ψ (x, t)) = 0
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le witness_assumptions.T_pos.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _),
    hT, h.2, mul_zero, zero_mul, sub_zero]

/-- As a function on the cylinder, a curve has zero weak spatial derivatives and zero Neumann
Laplacian. -/
private theorem Curve.space {g : ℝ → ℝ} (h : Curve g) :
    HasNeumannLaplacian witness.Ω witness.T (fun z => g z.2) (fun _ => 0) 0 := by
  have := witness_isFiniteMeasure
  have : (volume : Measure SpaceTime).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  refine ⟨⟨(time_memLp h.1.continuous).mono_exponent le_top, fun _ => MemLp.zero,
    fun ψ hψ i => ?_⟩, MemLp.zero, fun v _ => by simp⟩
  let e : SpaceTime := (EuclideanSpace.single i 1, 0)
  have hd (z : SpaceTime) : HasFDerivAt (fun z : SpaceTime => g z.2)
      (deriv g z.2 • ContinuousLinearMap.snd ℝ Space ℝ) z :=
    (h.1.differentiable one_ne_zero z.2).hasDerivAt.comp_hasFDerivAt z hasFDerivAt_snd
  have he (z : SpaceTime) : fderiv ℝ (fun z : SpaceTime => g z.2) z e = 0 := by
    rw [(hd z).fderiv]
    simp [e]
  have hg : Continuous fun z : SpaceTime => g z.2 := h.1.continuous.comp continuous_snd
  have h1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun z : SpaceTime => g z.2) (g := ψ) (v := e) (by simp [he])
    ((hg.mul ((hψ.1.continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport ((hψ.2.1.fderiv_apply ℝ _).mul_left))
    ((hg.mul hψ.1.continuous).integrable_of_hasCompactSupport hψ.2.1.mul_left)
    (fun z _ => (hd z).differentiableAt) fun z _ => hψ.1.differentiable (by simp) z
  simp only [he, zero_mul, integral_zero, neg_zero] at h1
  simp only [Pi.zero_apply, zero_mul, integral_zero, neg_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_]
  · exact h1
  · rw [fderiv_of_notMem_tsupport ℝ fun h => hz (hψ.2.2 h)]
    simp

/-! ### Solutions that depend on time alone

The witness has `α = β = χ = 1`, `P = 0`, `𝕙 = 1` and `F'(r) = r³ - r`. So, for continuously
differentiable functions `y` and `z` of time that vanish at `0`, the triple `(-y, y, z)` solves the
state system for the control `(0, z')` if `y' + y³ = z`, and the linearized system at the phase
`φ̄` in the direction `(0, z')` if `y' + 3 φ̄² y = z`. -/

private theorem witness_F₂ : iteratedDeriv 2 witness.F = fun r => 3 * r ^ 2 - 1 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext witness_deriv_F]
  funext r
  simp

private theorem witness_F₃ : iteratedDeriv 3 witness.F = fun r => 6 * r := by
  rw [iteratedDeriv_succ, witness_F₂]
  funext r
  simp
  ring

/-- The control `(0, z')`, for a function `z` of time. -/
private noncomputable def input (z : ℝ → ℝ) : Control := (0, fun w => deriv z w.2)

private theorem state_of_time {y z : ℝ → ℝ} (hy : Curve y) (hz : Curve z)
    (h : ∀ t, deriv y t + y t ^ 3 = z t) :
    witness.IsStateSolution (input z) (fun w => -y w.2) (fun w => y w.2) (fun w => z w.2) := by
  refine ⟨⟨_, _, _, _, _, _, _, _, _, hy.neg.time, hy.time, hz.time, hy.neg.space, hy.space,
    hz.space, ae_of_all _ fun w => ?_⟩, time_memLp hy.neg.1.continuous, time_memLp hz.1.continuous,
    (hy.1.continuous.comp continuous_snd).continuousOn, fun _ _ => by simp [witness_interval]⟩
  have h1 := h w.2
  simp only [witness_deriv_F, deriv.fun_neg, input]
  simp only [witness, Pi.zero_apply]
  exact ⟨by ring, by linarith, by ring⟩

private theorem linear_of_time {u : Control} {μb φb σb f₁ f₂ f₃ : SpaceTime → ℝ} {y z : ℝ → ℝ}
    (hy : Curve y) (hz : Curve z) (h : ∀ w : SpaceTime, f₁ w = 0 ∧
      deriv y w.2 + 3 * φb w ^ 2 * y w.2 = z w.2 + f₂ w ∧ deriv z w.2 = f₃ w) :
    witness.IsAuxLinearSolution u μb φb σb f₁ f₂ f₃ (fun w => -y w.2) (fun w => y w.2)
      (fun w => z w.2) := by
  refine ⟨_, _, _, _, _, _, _, _, _, hy.neg.time, hy.time, hz.time, hy.neg.space, hy.space,
    hz.space, ae_of_all _ fun w => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h w
  simp only [witness_F₂, deriv.fun_neg]
  simp only [witness, Pi.zero_apply, deriv_const]
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem linearized_of_time {u : Control} {μb φb σb : SpaceTime → ℝ} {y z : ℝ → ℝ}
    (hy : Curve y) (hz : Curve z)
    (h : ∀ w : SpaceTime, deriv y w.2 + 3 * φb w ^ 2 * y w.2 = z w.2) :
    witness.IsLinearizedSolution u μb φb σb (input z) (fun w => -y w.2) (fun w => y w.2)
      (fun w => z w.2) :=
  linear_of_time hy hz fun w => ⟨by simp [input], by simpa using h w, rfl⟩

private theorem bilinearized_of_time {u h k : Control}
    {μb φb σb ηh ξh θh ηk ξk θk : SpaceTime → ℝ} {y : ℝ → ℝ} (hy : Curve y)
    (h' : ∀ w : SpaceTime, deriv y w.2 + 3 * φb w ^ 2 * y w.2 = -(6 * φb w * ξh w * ξk w)) :
    witness.IsBilinearizedSolution u μb φb σb h k ηh ξh θh ηk ξk θk (fun w => -y w.2)
      (fun w => y w.2) (fun _ => 0) :=
  linear_of_time (z := fun _ => 0) hy ⟨contDiff_const, rfl⟩ fun w =>
    ⟨by simp [witness, iteratedDeriv_const], by simpa [witness_F₃] using h' w, by simp [witness]⟩

private theorem sqrt_integral_pos {c : ℝ} (hc : 0 < c) {f : SpaceTime → ℝ}
    (hf : ∀ z, f z = c * z.2 ^ 14) : 0 < √(∫ z in witness.Q, f z) := by
  have := witness_isFiniteMeasure
  have := witness_ae_neBot
  have hn (z : SpaceTime) : 0 ≤ f z := by rw [hf]; positivity
  have hi : Integrable f (volume.restrict witness.Q) := by
    rw [funext hf]
    exact (time_memLp (g := fun t => c * t ^ 14) (by fun_prop)).integrable le_top
  refine Real.sqrt_pos.2 ((integral_nonneg hn).lt_of_ne' fun h => ?_)
  obtain ⟨z, h1, h2⟩ := (((integral_eq_zero_iff_of_nonneg hn hi).1 h).and
    (ae_restrict_mem (Model.cylinder_open witness_assumptions).measurableSet)).exists
  have h3 : 0 < z.2 := h2.2.1
  rw [hf, Pi.zero_apply] at h1
  exact (by positivity : c * z.2 ^ 14 ≠ 0) h1

private theorem mem_ball {M : Model} {u : Control} (h₁ : MemLp u.1 ⊤ (volume.restrict M.Q))
    (h₂ : MemLp u.2 ⊤ (volume.restrict M.Q)) : u ∈ M.controlBall ((M.supNorm u).toReal + 1) :=
  ⟨h₁, h₂, (ENNReal.lt_ofReal_iff_toReal_lt (max_lt h₁.eLpNorm_lt_top h₂.eLpNorm_lt_top).ne).2
    (lt_add_one _)⟩

/-- **The hypotheses hold together with nonzero differences.** For the witness there are controls
`u, u'` in one ball `U_R` and directions `h, k`, with states, linearized and bilinearized
solutions, such that the linearized solutions in the direction `k` differ at `u` and `u'`, and so do
the bilinearized solutions. -/
example : ∃ (R : ℝ) (u u' h k : Control), u ∈ witness.controlBall R ∧ u' ∈ witness.controlBall R ∧
    MemLp h.1 ⊤ (volume.restrict witness.Q) ∧ MemLp h.2 ⊤ (volume.restrict witness.Q) ∧
    MemLp k.1 ⊤ (volume.restrict witness.Q) ∧ MemLp k.2 ⊤ (volume.restrict witness.Q) ∧
    ∃ μb φb σb μb' φb' σb' ηh ξh θh ηk ξk θk ηh' ξh' θh' ηk' ξk' θk' ν ψ ρ ν' ψ' ρ' :
        SpaceTime → ℝ,
      witness.IsStateSolution u μb φb σb ∧ witness.IsStateSolution u' μb' φb' σb' ∧
      witness.IsLinearizedSolution u μb φb σb h ηh ξh θh ∧
      witness.IsLinearizedSolution u μb φb σb k ηk ξk θk ∧
      witness.IsLinearizedSolution u' μb' φb' σb' h ηh' ξh' θh' ∧
      witness.IsLinearizedSolution u' μb' φb' σb' k ηk' ξk' θk' ∧
      0 < √(∫ z in witness.Q,
        ((ηk z - ηk' z) ^ 2 + (ξk z - ξk' z) ^ 2 + (θk z - θk' z) ^ 2)) ∧
      witness.IsBilinearizedSolution u μb φb σb h k ηh ξh θh ηk ξk θk ν ψ ρ ∧
      witness.IsBilinearizedSolution u' μb' φb' σb' h k ηh' ξh' θh' ηk' ξk' θk' ν' ψ' ρ' ∧
      0 < √(∫ z in witness.Q, ((ν z - ν' z) ^ 2 + (ψ z - ψ' z) ^ 2 + (ρ z - ρ' z) ^ 2)) := by
  let S : ℝ → ℝ := fun t => 2 * t + t ^ 6
  let H : ℝ → ℝ := fun t => 14 * t + 42 * t ^ 6 + 9 * t ^ 11
  let K : ℝ → ℝ := fun t => 2 * t + 3 * t ^ 6
  have hS : Curve S := ⟨by fun_prop, by simp [S]⟩
  have hH : Curve H := ⟨by fun_prop, by simp [H]⟩
  have hK : Curve K := ⟨by fun_prop, by simp [K]⟩
  have bdd {z : ℝ → ℝ} (hz : Curve z) : MemLp (input z).2 ⊤ (volume.restrict witness.Q) :=
    time_memLp (hz.1.continuous_deriv le_rfl)
  refine ⟨_, input S, 0, input H, input K, mem_ball MemLp.zero (bdd hS),
    ⟨MemLp.zero, MemLp.zero, by simpa [Model.supNorm] using by positivity⟩,
    MemLp.zero, bdd hH, MemLp.zero, bdd hK,
    _, _, _, 0, 0, 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    state_of_time (y := fun t => t ^ 2) ⟨by fun_prop, by simp⟩ hS fun t => ?_,
    witness_isStateSolution,
    linearized_of_time (y := fun t => 7 * t ^ 2 + 3 * t ^ 7) ⟨by fun_prop, by simp⟩ hH fun w => ?_,
    linearized_of_time (y := fun t => t ^ 2) ⟨by fun_prop, by simp⟩ hK fun w => ?_,
    linearized_of_time (y := fun t => 7 * t ^ 2 + 6 * t ^ 7 + 3 / 4 * t ^ 12)
      ⟨by fun_prop, by simp⟩ hH fun w => ?_,
    linearized_of_time (y := fun t => t ^ 2 + 3 / 7 * t ^ 7) ⟨by fun_prop, by simp⟩ hK
      fun w => ?_,
    sqrt_integral_pos (c := 18 / 49) (by norm_num) fun z => by ring,
    bilinearized_of_time (y := fun t => -6 * t ^ 7) ⟨by fun_prop, by simp⟩ fun w => ?_,
    bilinearized_of_time (y := fun _ => 0) ⟨by fun_prop, rfl⟩ fun w => by simp,
    sqrt_integral_pos (c := 72) (by norm_num) fun z => by ring⟩
  all_goals
    simp (disch := fun_prop) [S, H, K]
    ring

/-- **Uniqueness at one control.** For every model satisfying `Model.Assumptions` and every strong
solution for a bounded control, the estimates with `u = u'` show that two linearized solutions in
one bounded direction agree in `L²(Q)³`, and so do two bilinearized solutions. -/
example {M : Model} (hM : M.Assumptions) {u h k : Control}
    (u₁ : MemLp u.1 ⊤ (volume.restrict M.Q)) (u₂ : MemLp u.2 ⊤ (volume.restrict M.Q))
    (h₁ : MemLp h.1 ⊤ (volume.restrict M.Q)) (h₂ : MemLp h.2 ⊤ (volume.restrict M.Q))
    (k₁ : MemLp k.1 ⊤ (volume.restrict M.Q)) (k₂ : MemLp k.2 ⊤ (volume.restrict M.Q))
    {μ φ σ ηh ξh θh ηk ξk θk ηh' ξh' θh' ηk' ξk' θk' ν ψ ρ ν' ψ' ρ' : SpaceTime → ℝ}
    (hy : M.IsStateSolution u μ φ σ) (lh : M.IsLinearizedSolution u μ φ σ h ηh ξh θh)
    (lk : M.IsLinearizedSolution u μ φ σ k ηk ξk θk)
    (lh' : M.IsLinearizedSolution u μ φ σ h ηh' ξh' θh')
    (lk' : M.IsLinearizedSolution u μ φ σ k ηk' ξk' θk')
    (b : M.IsBilinearizedSolution u μ φ σ h k ηh ξh θh ηk ξk θk ν ψ ρ)
    (b' : M.IsBilinearizedSolution u μ φ σ h k ηh' ξh' θh' ηk' ξk' θk' ν' ψ' ρ') :
    ∫ z in M.Q, ((ηk z - ηk' z) ^ 2 + (ξk z - ξk' z) ^ 2 + (θk z - θk' z) ^ 2) = 0 ∧
      ∫ z in M.Q, ((ν z - ν' z) ^ 2 + (ψ z - ψ' z) ^ 2 + (ρ z - ρ' z) ^ 2) = 0 := by
  obtain ⟨K, H⟩ := derivatives_lipschitz M hM ((M.supNorm u).toReal + 1)
  obtain ⟨H₁, H₂⟩ := H u (mem_ball u₁ u₂) u (mem_ball u₁ u₂) h k h₁ h₂ k₁ k₂ _ _ _ _ _ _ hy hy
    _ _ _ _ _ _ _ _ _ _ _ _ lh lk lh' lk'
  replace H₂ := H₂ _ _ _ _ _ _ b b'
  have h0 : √(M.l2NormSq (u - u)) = 0 := by simp [Model.l2NormSq]
  simp only [h0, mul_zero, zero_mul] at H₁ H₂
  exact ⟨(Real.sqrt_eq_zero (integral_nonneg fun _ => by positivity)).1
      (H₁.antisymm (Real.sqrt_nonneg _)),
    (Real.sqrt_eq_zero (integral_nonneg fun _ => by positivity)).1
      (H₂.antisymm (Real.sqrt_nonneg _))⟩

end DomainsTest.Biology.CancerGenomics.ChemotacticTumourControlDerivativesLipschitz
