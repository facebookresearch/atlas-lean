/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.BCMRule
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import MathlibExt.Analysis.ODE.LinearizedStabilityExistence
public import MathlibExt.Analysis.ODE.LocalExponentialStability
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FinCases
import MathlibExt.Algebra.Polynomial.RouthHurwitzCubic
import MathlibExt.Analysis.ODE.LinearDifferentialStability

/-!
# Stability of a selective equilibrium in dynamic quadratic BCM plasticity

`threshold_timescale_stability` gives the two-input response equations, the linearization at
first-input selectivity and its spectrum, the sharp condition for linear asymptotic stability,
and local asymptotic stability in the strict stable regime.
-/

namespace Biology.Neuroscience.BCM

open Matrix MeasureTheory Filter Topology
open MathlibExt.Analysis.ODE WantedExt.Biology.BCMRuleWanted

private theorem bcm_spectral_cases (a b s : ℝ) (ha : 0 < a) (hb : 0 < b) (hs : s < 0) :
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![a, -a; 2 * b, -b]
    let J : Matrix (Fin 3) (Fin 3) ℝ := !![a, 0, -a; 0, s, 0; 2 * b, 0, -b]
    (∀ z : ℂ, z ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)) ↔
      z = (s : ℂ) ∨ z ∈ spectrum ℂ (B.map (algebraMap ℝ ℂ))) ∧
    (J.IsHurwitz ↔ a < b) ∧
    (a = b → ∀ z : ℂ, z ∈ spectrum ℂ (B.map (algebraMap ℝ ℂ)) ↔
      z = Complex.I * Real.sqrt (a * b) ∨ z = -(Complex.I * Real.sqrt (a * b))) ∧
    (b < a → ∃ z ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)), 0 < z.re) := by
  intro B J
  have hB (z : ℂ) : z ∈ spectrum ℂ (B.map (algebraMap ℝ ℂ)) ↔
      z ^ 2 + ((b - a : ℝ) : ℂ) * z + ((a * b : ℝ) : ℂ) = 0 := by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
    refine iff_of_eq (congrArg (· = (0 : ℂ)) ?_)
    simp [B, Matrix.det_fin_two, Algebra.algebraMap_eq_smul_one]
    ring
  have hJ (z : ℂ) : z ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)) ↔
      z = (s : ℂ) ∨ z ∈ spectrum ℂ (B.map (algebraMap ℝ ℂ)) := by
    rw [hB, ← sub_eq_zero (a := z) (b := (s : ℂ)), ← mul_eq_zero, spectrum.mem_iff,
      Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
    refine iff_of_eq (congrArg (· = (0 : ℂ)) ?_)
    simp [J, Matrix.det_fin_three, Algebra.algebraMap_eq_smul_one]
    ring
  have hcrit : B.IsHurwitz ↔ a < b := by
    simp only [Matrix.IsHurwitz, hB]
    simpa [Polynomial.IsHurwitz, mul_pos ha hb, sub_pos] using
      Polynomial.isHurwitz_monicQuadratic_iff (b - a) (a * b)
  have hstable : J.IsHurwitz ↔ a < b := by
    rw [← hcrit]
    constructor
    · exact fun h z hz => h z ((hJ z).mpr (.inr hz))
    · intro h z hz
      rcases (hJ z).mp hz with rfl | hmem
      · exact hs
      · exact h z hmem
  refine ⟨hJ, hstable, ?_, ?_⟩
  · intro hab z
    have hw : (Complex.I * Real.sqrt (a * b)) ^ 2 = -((a * b : ℝ) : ℂ) := by
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (mul_pos ha hb).le,
        neg_one_mul]
    rw [hB, sub_eq_zero.mpr hab.symm, Complex.ofReal_zero, zero_mul, add_zero,
      add_eq_zero_iff_eq_neg, ← sq_eq_sq_iff_eq_or_eq_neg, hw]
  · intro hba
    have hn : ¬ B.IsHurwitz := mt hcrit.mp (not_lt.mpr hba.le)
    unfold Matrix.IsHurwitz at hn
    push Not at hn
    obtain ⟨z, hz, -⟩ := hn
    refine ⟨z, (hJ z).mpr (.inr hz), ?_⟩
    -- The reflected active spectrum is strictly Hurwitz.
    have hneg := (Polynomial.isHurwitz_monicQuadratic_iff (a - b) (a * b)).mpr
      ⟨sub_pos.mpr hba, mul_pos ha hb⟩
    have hroot := (hB z).mp hz
    have h : (-z).re < 0 := by
      apply hneg
      simp only [Polynomial.aeval_add, Polynomial.aeval_mul, Polynomial.aeval_X,
        Polynomial.aeval_C, map_pow]
      rw [← neg_sub b a, map_neg, neg_mul_neg, neg_sq]
      exact hroot
    simpa using h

private theorem bcm_local_stability {F : (Fin 3 → ℝ) → Fin 3 → ℝ} {e : Fin 3 → ℝ}
    {J : Matrix (Fin 3) (Fin 3) ℝ} (he : F e = 0)
    (hd : HasFDerivAt F J.toLin'.toContinuousLinearMap e) (hJ : J.IsHurwitz)
    (hc : ContDiffAt ℝ 1 F e) :
    IsLyapunovStable F e ∧ ∃ r > 0, ∀ y : Fin 3 → ℝ, ‖y - e‖ < r →
      (∃ x, x 0 = y ∧ IsForwardSolution F x) ∧
        ∀ x, x 0 = y → IsForwardSolution F x → Tendsto x atTop (𝓝 e) := by
  obtain ⟨r, C, α, hr, hC, hα, hsol⟩ :=
    LinearizedStability.exists_solution_and_decay_of_contDiffAt he hd hJ hc
  have hexp : IsLocallyExponentiallyStable F e :=
    ⟨r, C, α, hr, hC, hα, fun x hx h₀ => (hsol _ h₀).2 x hx rfl⟩
  refine ⟨hexp.isLyapunovStable, r, hr, fun y hy => ⟨(hsol y hy).1, ?_⟩⟩
  intro x hx₀ hx
  have hlim : Tendsto (fun t : ℝ => Real.exp (-(α * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hα)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ (by
    simpa using (hlim.const_mul C).mul_const ‖y - e‖)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using (hsol y hy).2 x hx hx₀ t ht

/-- The two quadratic BCM response rates and the threshold form a three-dimensional system.
The two orthonormal inputs in real coordinate space have positive probabilities `p₁` and `p₂`
summing to one. The weight time `τw`, threshold time `τθ` and activity scale `v₀` are positive.
Projecting the averaged weight drift onto the inputs gives rates `pₖ vₖ (vₖ - θ) / τw`.
The threshold rate is `(-θ + (p₁ v₁² + p₂ v₂²) / v₀) / τθ`. At the equilibrium
`(v₀ / p₁, 0, v₀ / p₁)` the silent response decouples with eigenvalue `-(p₂ / p₁) * (v₀ / τw)`.
The other two coordinates have Jacobian `!![a, -a; 2 * b, -b]`, trace `a - b` and positive
determinant `v₀ / (τw * τθ)`, where `a = v₀ / τw` and `b = 1 / τθ`.

The full Jacobian is Hurwitz exactly when `τθ < τw / v₀`. Equivalently, all real solutions of
the linearized equation on positive times tend to zero. Under this strict inequality the
nonlinear equilibrium is Lyapunov stable in response and threshold coordinates, nearby initial
states admit forward solutions, and all such solutions converge to it. Forward solutions have
a two-sided derivative at every nonnegative time. At equality the active block has spectrum
`±i√(v₀ / (τw * τθ))`. Above the threshold the full Jacobian has an eigenvalue with positive
real part. No nonlinear stability or bifurcation conclusion is asserted at equality. -/
public theorem threshold_timescale_stability (p₁ p₂ v₀ τw τθ : ℝ)
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp : p₁ + p₂ = 1)
    (hv₀ : 0 < v₀) (hw : 0 < τw) (ht : 0 < τθ) :
    let μ : Measure (Fin 2) := ENNReal.ofReal p₁ • Measure.dirac 0 +
      ENNReal.ofReal p₂ • Measure.dirac 1
    let F : (Fin 3 → ℝ) → Fin 3 → ℝ := fun x =>
      ![p₁ * modification (x 0) (x 2) / τw, p₂ * modification (x 1) (x 2) / τw,
        (-x 2 + (p₁ * x 0 ^ 2 + p₂ * x 1 ^ 2) / v₀) / τθ]
    let e : Fin 3 → ℝ := ![v₀ / p₁, 0, v₀ / p₁]
    let a := v₀ / τw
    let b := 1 / τθ
    let s := -(p₂ / p₁) * a
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![a, -a; 2 * b, -b]
    let J : Matrix (Fin 3) (Fin 3) ℝ := !![a, 0, -a; 0, s, 0; 2 * b, 0, -b]
    IsProbabilityMeasure μ ∧
    (∀ {n : ℕ} (u : Fin 2 → Fin n → ℝ),
      (∀ j k, response (u j) (u k) = if j = k then 1 else 0) →
      ∀ (w : Fin n → ℝ) (θ : ℝ),
        F ![response w (u 0), response w (u 1), θ] =
          ![response (weightField μ u τw w θ) (u 0), response (weightField μ u τw w θ) (u 1),
            thresholdField μ u τθ v₀ w θ]) ∧
    F e = 0 ∧ HasFDerivAt F J.toLin'.toContinuousLinearMap e ∧
    s < 0 ∧ B.det = v₀ / (τw * τθ) ∧ 0 < B.det ∧ B.trace = v₀ / τw - 1 / τθ ∧
    (∀ z : ℂ, z ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)) ↔
      z = (s : ℂ) ∨ z ∈ spectrum ℂ (B.map (algebraMap ℝ ℂ))) ∧
    (J.IsHurwitz ↔ τθ < τw / v₀) ∧
    ((∀ x : ℝ → Fin 3 → ℝ, (∀ t : ℝ, 0 < t → HasDerivAt x (J *ᵥ x t) t) →
      Tendsto x atTop (𝓝 0)) ↔ τθ < τw / v₀) ∧
    (τθ < τw / v₀ → IsLyapunovStable F e ∧ ∃ r > 0, ∀ y : Fin 3 → ℝ, ‖y - e‖ < r →
      (∃ x, x 0 = y ∧ IsForwardSolution F x) ∧
        ∀ x, x 0 = y → IsForwardSolution F x → Tendsto x atTop (𝓝 e)) ∧
    (τθ = τw / v₀ → ∀ z : ℂ, z ∈ spectrum ℂ (B.map (algebraMap ℝ ℂ)) ↔
      z = Complex.I * Real.sqrt (v₀ / (τw * τθ)) ∨
      z = -(Complex.I * Real.sqrt (v₀ / (τw * τθ)))) ∧
    (τw / v₀ < τθ → ∃ z ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)), 0 < z.re) := by
  intro μ F e a b s B J
  have hμ : IsProbabilityMeasure μ := by
    constructor
    simp [μ, ← ENNReal.ofReal_add hp₁.le hp₂.le, hp]
  refine ⟨hμ, ?_, ?_⟩
  · intro n u hu w θ
    have havg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        (f : Fin 2 → E) : ∫ k, f k ∂μ = p₁ • f 0 + p₂ • f 1 := by
      rw [integral_fintype (Integrable.of_finite), Fin.sum_univ_two]
      simp [Measure.real, μ, hp₁.le, hp₂.le]
    have horth (j k : Fin 2) : u j ⬝ᵥ u k = if j = k then 1 else 0 := hu j k
    rw [weightField, havg, thresholdField, quasiSteadyThreshold, havg]
    funext i
    fin_cases i <;>
      simp [F, response, smul_dotProduct, add_dotProduct, horth, div_eq_mul_inv] <;> ring
  have he : F e = 0 := by
    have heq : p₁ * (v₀ / p₁) ^ 2 / v₀ = v₀ / p₁ := by field_simp
    funext i
    fin_cases i <;> simp [F, e, modification, heq]
  have hd : HasFDerivAt F J.toLin'.toContinuousLinearMap e := by
    let d (i : Fin 3) := hasFDerivAt_apply (𝕜 := ℝ) i e
    have dv (i : Fin 3) (p : ℝ) :=
      (((d i).mul ((d i).sub (d 2))).const_mul p).mul_const τw⁻¹
    have dq := ((((d 0).pow 2).const_mul p₁).add (((d 1).pow 2).const_mul p₂)).mul_const v₀⁻¹
    have dθ := (((d 2).neg).add dq).mul_const τθ⁻¹
    apply hasFDerivAt_pi'.mpr
    intro i
    fin_cases i <;> dsimp [F, modification] <;> simp only [div_eq_mul_inv]
    · convert dv 0 p₁ using 1
      ext y
      change (J *ᵥ y) 0 = _
      simp [J, a, e, mulVec, dotProduct, Fin.sum_univ_three]
      field_simp
      ring
    · convert dv 1 p₂ using 1
      ext y
      change (J *ᵥ y) 1 = _
      simp [J, a, s, e, mulVec, dotProduct, Fin.sum_univ_three]
      field_simp
    · convert dθ using 1
      ext y
      change (J *ᵥ y) 2 = _
      simp [J, b, e, mulVec, dotProduct, Fin.sum_univ_three]
      field_simp
      ring
  have ha : 0 < a := div_pos hv₀ hw
  have hb : 0 < b := one_div_pos.mpr ht
  have hs : s < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos hp₂ hp₁)) ha
  have hab : a * b = v₀ / (τw * τθ) := by rw [div_mul_div_comm, mul_one]
  have hdet : B.det = v₀ / (τw * τθ) := by
    rw [← hab, Matrix.det_fin_two_of]
    ring
  have htrace : B.trace = v₀ / τw - 1 / τθ := by
    simp [B, a, b, Matrix.trace_fin_two, sub_eq_add_neg]
  obtain ⟨hspec, hcrit, hbound, hpos⟩ := bcm_spectral_cases a b s ha hb hs
  have hstable : J.IsHurwitz ↔ τθ < τw / v₀ := by
    rw [hcrit, div_lt_div_iff₀ hw ht, lt_div_iff₀ hv₀, one_mul, mul_comm]
  refine ⟨he, hd, hs, hdet, hdet.symm ▸ div_pos hv₀ (mul_pos hw ht), htrace, hspec,
    hstable, ?_, ?_, ?_, ?_⟩
  · exact ((LinearDifferentialStability.linear_differential_stability_criterion J
      (fun v => ‖v‖) zero_lt_one zero_lt_one (by simp) (by simp)).out 3 1).trans hstable
  · intro h
    apply bcm_local_stability he hd (hstable.mpr h)
    suffices ContDiff ℝ 1 F from this.contDiffAt
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> dsimp [F, modification] <;> fun_prop
  · intro h
    rw [← hab]
    apply hbound
    rw [div_eq_div_iff hw.ne' ht.ne', h, one_mul]
    field_simp
  · intro h
    apply hpos
    rw [div_lt_div_iff₀ ht hw, one_mul, mul_comm]
    exact (div_lt_iff₀ hv₀).mp h

end Biology.Neuroscience.BCM
