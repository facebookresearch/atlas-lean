/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import MathlibExt.Probability.Statistics.FisherInformation
import MathlibExt.Probability.Distributions.ExponentialMoments
import MathlibExt.Probability.Statistics.FisherInformationExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Algebra.Order.Star.Real

/-!
# Equilibria and information index of a Darwinian population model

Kwessi's discrete-time Darwinian model of a population of density `x_t` whose mean trait `θ_t`
moves along the selection gradient is

  `x_{t+1} = x_t G(x_t, θ_t)`,   `θ_{t+1} = θ_t + σ² ∂_θ ln G(x_t, θ_t)`,

with the fitness generating function `G(x, θ) = b(θ) e^{-c_u(θ) x}`, the birth rate
`b(θ) = b₀ e^{-θ²/(2w²)}` and the competition coefficient `c_u(θ) = c₀ e^{-κ(θ - u)}`. A
nontrivial equilibrium is a fixed point `(x, θ)` of the map with `x ≠ 0`; `x` may be negative.

Let `b₀, w, c₀, κ > 0`, `u` real and `σ ≠ 0`, and put `ξ₁ = 1/κ² + 2w² ln b₀` and
`θ₊ = -1/κ + √ξ₁`, `θ₋ = -1/κ - √ξ₁`. Then:

* the nontrivial equilibria are the points `(x, θ)` with `x ≠ 0`, `G(x, θ) = 1` and
  `∂_θ ln G(x, θ) = 0`;
* there is none if `ξ₁ < 0`; exactly one, with `θ = -1/κ`, if `ξ₁ = 0`; exactly two, with
  `θ = θ₊` and `θ = θ₋`, if `ξ₁ > 0` and `b₀ ≠ 1`; and exactly one, with `θ = θ₋ = -2/κ`, if
  `b₀ = 1`, since then `θ₊ = 0` gives `x = 0`. The last case corrects Proposition 3.3 of the
  source, which claims two nontrivial fixed points whenever `ξ₁ > 0`;
* every nontrivial equilibrium has `x = ln b(θ) / c_u(θ) = θ / (κ w² c_u(θ))`, so `x > 0` iff
  `θ > 0`; for `ξ₁ ≥ 0`, `θ₋ < 0`, so the equilibrium with `θ = θ₋` has `x < 0`, as has the one
  for `ξ₁ = 0`; and an equilibrium with `x > 0` exists iff `b₀ > 1`, and it is then unique, with
  `θ = θ₊`.

Under the same hypotheses, the information index `I(θ) = 1/w² + κ² Γ_u(θ)`, with
`Γ_u = b / c_u`, which the source calls the Fisher information of the system, satisfies:

* `Γ_u(θ) = (b₀/c₀) exp(-θ²/(2w²) + κ(θ - u))` and
  `I(θ) = 1/w² + κ² c_u(θ) ∫₀^∞ x G(x, θ) dx`;
* `∫₀^∞ G(x, θ) dx = Γ_u(θ)`, so `G(·, θ)` is a probability density on `(0, ∞)` iff
  `Γ_u(θ) = 1`; the normalized density `G(·, θ) / Γ_u(θ) = c_u(θ) e^{-c_u(θ) x}` has Fisher
  information `κ²` at every `θ`, a function of `θ` that `I` is not; and
  `-∫₀^∞ ∂²_θ ln G(x, θ) G(x, θ) dx = (1/w² + κ²) Γ_u(θ)`;
* `I` has its strict maximum at `θ = w²κ`, where it equals `1/w² + κ² (b₀/c₀) e^{(wκ)²/2 - κu}`.

For `n` traits with `b(Θ) = b₀ exp(-∑ᵢ θᵢ²/(2wᵢ²))` and `c_U(Θ) = c₀ exp(-∑ᵢ κᵢ(θᵢ - uᵢ))`,
the index matrix `diag(w₁⁻², …, wₙ⁻²) + Γ_U(Θ) κ κᵀ`, with `Γ_U = b / c_U`, is positive definite
whenever `b₀, c₀ > 0` and every `wᵢ ≠ 0`.

## Main definitions

* `Model`, `MultiTraitModel`: the parameters of the one-trait and the `n`-trait model.
* `Model.birthRate`, `Model.competition`, `Model.fitness`: `b`, `c_u` and `G`.
* `Model.step`: the map of the dynamics.
* `Model.nontrivialEquilibria`: its fixed points with `x ≠ 0`.
* `Model.birthCompetitionRatio`, `Model.informationIndex`: `Γ_u` and `I`.
* `MultiTraitModel.birthCompetitionRatio`, `MultiTraitModel.indexMatrix`: `Γ_U` and the index
  matrix.

## Main results

* `Model.equilibria_and_informationIndex`: for `b₀, w, c₀, κ > 0`, `u` real and `σ ≠ 0`, the
  statements above on the equilibria and on `I`, and, for every `n`-trait model with
  `b₀, c₀ > 0` and every `wᵢ ≠ 0`, the positive definiteness of the index matrix. The normalized
  density and its Fisher information come from `lawOf_exponential_eq_expMeasure` and
  `fisherInformation_exponential` in the module
  `MathlibExt.Probability.Statistics.FisherInformationExponential`.

## Conventions

* `step` and the other definitions accept arbitrary real parameters. Where a formula is
  undefined, `x / 0` is read as `0`, `ln y` as `ln |y|` with `ln 0` read as `0`, and a derivative
  as `0` where the function is not differentiable; under the hypotheses above none of these
  readings is needed.
* Integrals over `(0, ∞)` are taken against Lebesgue measure, with the integral of a function
  that is not integrable read as `0`. The measure with density `f` on `(0, ∞)`, negative values
  of `f` read as `0`, is `lawOf`, and the Fisher information of a family of densities `p θ` is
  `fisherInformation`, `∫ (∂_θ p θ x)² / p θ x dx`, with the integrand read as `0` where
  `p θ x = 0`.
* Equilibria are counted as distinct pairs `(x, θ)`.

## References

* E. Kwessi, "Information theory in a Darwinian evolution population dynamics model",
  arXiv:2403.05044 (2024), Section 3: system (3.1) and the fixed-point equations (3.2),
  Theorem 3.1, Corollary 3.2, Proposition 3.3, Theorem 3.6, and Appendices A1, A2 and B.
* The article was published under the same title in *Symmetry* 16 (2024), 1522. Only the
  preprint was read; the numbering of sections, equations and results used here is the
  preprint's.
-/

@[expose] public section

namespace Domains.Biology.Ecology.DarwinianTraitDynamics

open MeasureTheory Set Real Matrix
open MathlibExt.Probability.Statistics.FisherInformation

/-- **Parameters of the Darwinian population model.** The birth rate `b₀` at the trait `0`
(the maximal birth rate when `b₀ > 0`), the width `w` of the Gaussian birth-rate profile, the
competition coefficient `c₀`, the trait sensitivity `κ` of competition, the reference trait `u`
and the speed of evolution `σ`, which enters the trait update as `σ²`. The fields are arbitrary
real numbers; the source takes a constant `u` and positive constants `σ, b₀, c₀, κ, w`.

Source: E. Kwessi, "Information theory in a Darwinian evolution population dynamics model",
arXiv:2403.05044 (2024), Section 3.1, system (3.1). -/
structure Model where
  /-- The birth rate `b₀` at the trait `0` (the maximal birth rate when `b₀ > 0`). -/
  b₀ : ℝ
  /-- The width `w` of the birth-rate profile. -/
  w : ℝ
  /-- The competition coefficient `c₀`. -/
  c₀ : ℝ
  /-- The trait sensitivity `κ` of competition. -/
  κ : ℝ
  /-- The reference trait `u`. -/
  u : ℝ
  /-- The speed of evolution `σ`; the trait update uses `σ²`. -/
  σ : ℝ

namespace Model

variable (M : Model)

/-- **Birth rate of the Darwinian population model.** The Gaussian profile
`b(θ) = b₀ exp(-θ² / (2 w²))` of the trait `θ`, for arbitrary real `b₀` and `w`, with `θ² / 0`
read as `0` when `w = 0`.

Kwessi's version: `b(θ) = b₀ e^{-θ²/(2w²)}`, for positive constants `b₀` (the initial birth
rate) and `w` (the standard deviation of the distribution of birth rates).

Source: E. Kwessi, "Information theory in a Darwinian evolution population dynamics model",
arXiv:2403.05044 (2024), Section 3.1, system (3.1). -/
noncomputable def birthRate (θ : ℝ) : ℝ := M.b₀ * exp (-(θ ^ 2 / (2 * M.w ^ 2)))

/-- **Competition coefficient of the Darwinian population model.** The coefficient
`c_u(θ) = c₀ exp(-κ (θ - u))` at the trait `θ`.

Source: E. Kwessi, "Information theory in a Darwinian evolution population dynamics model",
arXiv:2403.05044 (2024), Section 3.1, system (3.1). -/
noncomputable def competition (θ : ℝ) : ℝ := M.c₀ * exp (-(M.κ * (θ - M.u)))

/-- **Fitness generating function of the Darwinian population model.** The function
`G(x, θ) = b(θ) exp(-c_u(θ) x)` of the density `x` and the trait `θ`, where `b` is `birthRate`
and `c_u` is `competition`.

Source: E. Kwessi, "Information theory in a Darwinian evolution population dynamics model",
arXiv:2403.05044 (2024), Section 3.1, system (3.1). -/
noncomputable def fitness (x θ : ℝ) : ℝ := M.birthRate θ * exp (-(M.competition θ * x))

/-- **Map of the Darwinian population model.** The update
`(x, θ) ↦ (x G(x, θ), θ + σ² ∂_θ ln G(x, θ))` of the density `x` and the mean trait `θ`, where
`G` is `fitness` and `∂_θ ln G(x, θ)` is the derivative at `θ` of `θ' ↦ ln G(x, θ')`, for
arbitrary real parameters: `ln y` is read as `ln |y|`, with `ln 0` read as `0`, and the
derivative is read as `0` where that function is not differentiable.

Kwessi's version, system (3.1): `x_{t+1} = x_t G(x_t, θ_t, u_t)`,
`θ_{t+1} = θ_t + σ² g(x_t, θ_t, u_t)`, with `G(x, θ, u) = b(θ) e^{-c_u(θ) x}` and the score
`g = ∂_θ ln G`, for a constant `u` and positive constants `σ, b₀, c₀, κ, w`.

Source: E. Kwessi, "Information theory in a Darwinian evolution population dynamics model",
arXiv:2403.05044 (2024), Section 3.1, system (3.1). -/
noncomputable def step (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * M.fitness p.1 p.2, p.2 + M.σ ^ 2 * deriv (fun θ => Real.log (M.fitness p.1 θ)) p.2)

/-- **Nontrivial equilibria of the Darwinian population model.** The fixed points `(x, θ)` of
`step` with density `x ≠ 0`; the density `x` may be negative.

Source: E. Kwessi, "Information theory in a Darwinian evolution population dynamics model",
arXiv:2403.05044 (2024), Section 3.1, Proposition 3.3. -/
def nontrivialEquilibria : Set (ℝ × ℝ) := {p | p.1 ≠ 0 ∧ Function.IsFixedPt M.step p}

/-- **Birth–competition ratio of the Darwinian population model.** The ratio
`Γ_u(θ) = b(θ) / c_u(θ)`, where `b` is `birthRate` and `c_u` is `competition`, for arbitrary
real parameters, with `x / 0` read as `0`.

Kwessi's version, Theorem 3.1: `Γ_u(θ) = b(θ)/c_u(θ)` for the model (3.1), with a constant `u`
and positive constants `b₀, c₀, κ, w`.

Source: E. Kwessi, "Information theory in a Darwinian evolution population dynamics model",
arXiv:2403.05044 (2024), Theorem 3.1. -/
noncomputable def birthCompetitionRatio (θ : ℝ) : ℝ := M.birthRate θ / M.competition θ

/-- **Information index of the Darwinian population model.** The index
`I(θ) = 1 / w² + κ² Γ_u(θ)`, where `Γ_u` is `birthCompetitionRatio`, for arbitrary real
parameters, with `1 / 0` read as `0`.

Kwessi's version, Theorem 3.1: for the model (3.1), with a constant `u` and positive constants
`b₀, c₀, κ, w`, the expression `I(θ) = 1/ω² + κ² Γ_u(θ)`, printed with `ω` for `w`, which the
source calls the Fisher information of the system.

Source: E. Kwessi, "Information theory in a Darwinian evolution population dynamics model",
arXiv:2403.05044 (2024), Theorem 3.1. -/
noncomputable def informationIndex (θ : ℝ) : ℝ :=
  1 / M.w ^ 2 + M.κ ^ 2 * M.birthCompetitionRatio θ

/-! ### Positivity, logarithms and derivatives -/

private lemma birthRate_pos (hb₀ : 0 < M.b₀) (θ : ℝ) : 0 < M.birthRate θ := by
  unfold birthRate
  positivity

private lemma competition_pos (hc₀ : 0 < M.c₀) (θ : ℝ) : 0 < M.competition θ := by
  unfold competition
  positivity

private lemma fitness_pos (hb₀ : 0 < M.b₀) (x θ : ℝ) : 0 < M.fitness x θ :=
  mul_pos (M.birthRate_pos hb₀ θ) (exp_pos _)

private lemma log_birthRate (hb₀ : 0 < M.b₀) (θ : ℝ) :
    Real.log (M.birthRate θ) = Real.log M.b₀ - θ ^ 2 / (2 * M.w ^ 2) := by
  unfold birthRate
  rw [Real.log_mul hb₀.ne' (exp_pos _).ne', Real.log_exp]
  ring

private lemma log_fitness (hb₀ : 0 < M.b₀) (x θ : ℝ) :
    Real.log (M.fitness x θ) =
      Real.log M.b₀ - θ ^ 2 / (2 * M.w ^ 2) - M.competition θ * x := by
  unfold fitness
  rw [Real.log_mul (M.birthRate_pos hb₀ θ).ne' (exp_pos _).ne', Real.log_exp,
    M.log_birthRate hb₀]
  ring

private lemma hasDerivAt_competition (θ : ℝ) :
    HasDerivAt M.competition (-(M.κ * M.competition θ)) θ := by
  have h1 : HasDerivAt (fun θ' => -(M.κ * (θ' - M.u))) (-(M.κ * 1)) θ :=
    (((hasDerivAt_id θ).sub_const M.u).const_mul M.κ).neg
  have h2 := h1.exp.const_mul M.c₀
  unfold competition
  convert h2 using 1
  ring

private lemma hasDerivAt_log_fitness (hb₀ : 0 < M.b₀) (x θ : ℝ) :
    HasDerivAt (fun θ' => Real.log (M.fitness x θ'))
      (-θ / M.w ^ 2 + M.κ * M.competition θ * x) θ := by
  have h : (fun θ' => Real.log (M.fitness x θ')) =
      fun θ' => Real.log M.b₀ - θ' ^ 2 / (2 * M.w ^ 2) - M.competition θ' * x := by
    funext θ'
    exact M.log_fitness hb₀ x θ'
  rw [h]
  have h2 := ((hasDerivAt_pow 2 θ).div_const (2 * M.w ^ 2)).const_sub (Real.log M.b₀)
  have h3 := (M.hasDerivAt_competition θ).mul_const x
  convert h2.sub h3 using 1
  push_cast
  ring

private lemma deriv_log_fitness (hb₀ : 0 < M.b₀) (x θ : ℝ) :
    deriv (fun θ' => Real.log (M.fitness x θ')) θ = -θ / M.w ^ 2 + M.κ * M.competition θ * x :=
  (M.hasDerivAt_log_fitness hb₀ x θ).deriv

private lemma deriv_deriv_log_fitness (hb₀ : 0 < M.b₀) (x θ : ℝ) :
    deriv (deriv fun θ' => Real.log (M.fitness x θ')) θ =
      -(1 / M.w ^ 2) - M.κ ^ 2 * M.competition θ * x := by
  have h : (deriv fun θ' => Real.log (M.fitness x θ')) =
      fun θ' => -θ' / M.w ^ 2 + M.κ * M.competition θ' * x := by
    funext θ'
    exact M.deriv_log_fitness hb₀ x θ'
  rw [h]
  have h2 : HasDerivAt (fun θ' => -θ' / M.w ^ 2 + M.κ * M.competition θ' * x)
      (-1 / M.w ^ 2 + M.κ * -(M.κ * M.competition θ) * x) θ :=
    ((hasDerivAt_id θ).neg.div_const (M.w ^ 2)).add
      (((M.hasDerivAt_competition θ).const_mul M.κ).mul_const x)
  rw [h2.deriv]
  ring

/-! ### Nontrivial equilibria -/

private lemma mem_nontrivialEquilibria_iff_fitness (hσ : M.σ ≠ 0) (x θ : ℝ) :
    (x, θ) ∈ M.nontrivialEquilibria ↔
      x ≠ 0 ∧ M.fitness x θ = 1 ∧ deriv (fun θ' => Real.log (M.fitness x θ')) θ = 0 := by
  simp only [nontrivialEquilibria, Set.mem_ofPred_eq, Function.IsFixedPt, step, Prod.mk.injEq]
  constructor
  · rintro ⟨hx, h1, h2⟩
    refine ⟨hx, mul_left_cancel₀ hx (h1.trans (mul_one x).symm), ?_⟩
    have h3 : M.σ ^ 2 * deriv (fun θ' => Real.log (M.fitness x θ')) θ = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_left (pow_ne_zero 2 hσ)
  · rintro ⟨hx, h1, h2⟩
    exact ⟨hx, by rw [h1, mul_one], by rw [h2, mul_zero, add_zero]⟩

private lemma mem_nontrivialEquilibria_iff (hb₀ : 0 < M.b₀) (hw : 0 < M.w) (hc₀ : 0 < M.c₀)
    (hκ : 0 < M.κ) (hσ : M.σ ≠ 0) (x θ : ℝ) :
    (x, θ) ∈ M.nontrivialEquilibria ↔
      θ ≠ 0 ∧ (θ + 1 / M.κ) ^ 2 = 1 / M.κ ^ 2 + 2 * M.w ^ 2 * Real.log M.b₀ ∧
        x = θ / (M.κ * M.w ^ 2 * M.competition θ) := by
  have hc := M.competition_pos hc₀ θ
  have hG : M.fitness x θ = 1 ↔
      Real.log M.b₀ - θ ^ 2 / (2 * M.w ^ 2) - M.competition θ * x = 0 := by
    rw [← M.log_fitness hb₀]
    exact ⟨fun h => by rw [h, Real.log_one],
      fun h => Real.eq_one_of_pos_of_log_eq_zero (M.fitness_pos hb₀ x θ) h⟩
  rw [M.mem_nontrivialEquilibria_iff_fitness hσ, M.deriv_log_fitness hb₀, hG]
  have hw2 : M.w ^ 2 ≠ 0 := by positivity
  have hκ0 : M.κ ≠ 0 := hκ.ne'
  have hd : M.κ * M.w ^ 2 * M.competition θ ≠ 0 := by positivity
  constructor
  · rintro ⟨hx, h1, h2⟩
    have hx' : x = θ / (M.κ * M.w ^ 2 * M.competition θ) := by
      rw [eq_div_iff hd]
      field_simp at h2
      linarith
    refine ⟨?_, ?_, hx'⟩
    · rintro rfl
      exact hx (by simpa using hx')
    · rw [hx'] at h1
      field_simp at h1
      field_simp
      linear_combination (-M.κ) * h1
  · rintro ⟨hθ, h1, hx⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hx]
      exact div_ne_zero hθ hd
    · rw [hx]
      field_simp
      field_simp at h1
      apply mul_left_cancel₀ hκ0
      linear_combination (-1 : ℝ) * h1
    · rw [hx]
      field_simp
      ring

/-! ### The information index -/

private lemma birthCompetitionRatio_eq (θ : ℝ) :
    M.birthCompetitionRatio θ =
      M.b₀ / M.c₀ * exp (-(θ ^ 2 / (2 * M.w ^ 2)) + M.κ * (θ - M.u)) := by
  unfold birthCompetitionRatio birthRate competition
  rw [Real.exp_add, show M.κ * (θ - M.u) = -(-(M.κ * (θ - M.u))) by ring,
    Real.exp_neg (-(M.κ * (θ - M.u)))]
  field_simp

private lemma integral_fitness_mul (hc₀ : 0 < M.c₀) (θ : ℝ) (f : ℝ → ℝ) :
    ∫ x in Ioi 0, M.fitness x θ * f x =
      M.birthCompetitionRatio θ * ∫ x, f x ∂(ProbabilityTheory.expMeasure (M.competition θ)) := by
  have hc := M.competition_pos hc₀ θ
  rw [ProbabilityTheory.integral_expMeasure_eq_setIntegral hc, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
  simp only [fitness, birthCompetitionRatio]
  field_simp

private lemma integral_fitness (hc₀ : 0 < M.c₀) (θ : ℝ) :
    ∫ x in Ioi 0, M.fitness x θ = M.birthCompetitionRatio θ := by
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure (M.competition_pos hc₀ θ)
  have h := M.integral_fitness_mul hc₀ θ (fun _ => 1)
  simp only [mul_one, integral_const, smul_eq_mul, probReal_univ] at h
  exact h

private lemma integral_mul_fitness (hc₀ : 0 < M.c₀) (θ : ℝ) :
    ∫ x in Ioi 0, x * M.fitness x θ = M.birthCompetitionRatio θ * (M.competition θ)⁻¹ := by
  have h := M.integral_fitness_mul hc₀ θ (fun x => x)
  rw [ProbabilityTheory.integral_id_expMeasure (M.competition_pos hc₀ θ)] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  ring

private lemma integrableOn_fitness (hc₀ : 0 < M.c₀) (θ : ℝ) :
    IntegrableOn (fun x => M.fitness x θ) (Ioi 0) := by
  have h : IntegrableOn (fun x => M.birthRate θ * exp (-M.competition θ * x)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (M.competition_pos hc₀ θ)) 0).const_mul _
  simpa only [fitness, neg_mul] using h

private lemma integral_deriv_deriv_log_fitness (hb₀ : 0 < M.b₀) (hc₀ : 0 < M.c₀) (θ : ℝ) :
    -(∫ x in Ioi 0, deriv (deriv fun θ' => Real.log (M.fitness x θ')) θ * M.fitness x θ) =
      (1 / M.w ^ 2 + M.κ ^ 2) * M.birthCompetitionRatio θ := by
  have hc := M.competition_pos hc₀ θ
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure hc
  have h : ∀ x, deriv (deriv fun θ' => Real.log (M.fitness x θ')) θ * M.fitness x θ =
      -(M.fitness x θ * (1 / M.w ^ 2 + M.κ ^ 2 * M.competition θ * x)) := by
    intro x
    rw [M.deriv_deriv_log_fitness hb₀]
    ring
  have hA : Integrable (fun x : ℝ => M.κ ^ 2 * M.competition θ * x)
      (ProbabilityTheory.expMeasure (M.competition θ)) :=
    (ProbabilityTheory.integrable_id_expMeasure hc).const_mul _
  simp_rw [h]
  rw [integral_neg, neg_neg, M.integral_fitness_mul hc₀, integral_add (integrable_const _) hA,
    integral_const, integral_const_mul, ProbabilityTheory.integral_id_expMeasure hc]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  field_simp

private lemma informationIndex_eq (hw : 0 < M.w) (θ : ℝ) :
    M.informationIndex θ = 1 / M.w ^ 2 + M.κ ^ 2 * (M.b₀ / M.c₀) *
      exp ((M.w * M.κ) ^ 2 / 2 - M.κ * M.u - (θ - M.w ^ 2 * M.κ) ^ 2 / (2 * M.w ^ 2)) := by
  rw [informationIndex, M.birthCompetitionRatio_eq]
  have hw2 : M.w ^ 2 ≠ 0 := by positivity
  have : -(θ ^ 2 / (2 * M.w ^ 2)) + M.κ * (θ - M.u) =
      (M.w * M.κ) ^ 2 / 2 - M.κ * M.u - (θ - M.w ^ 2 * M.κ) ^ 2 / (2 * M.w ^ 2) := by
    field_simp
    ring
  rw [this]
  ring

private lemma informationIndex_lt (hb₀ : 0 < M.b₀) (hw : 0 < M.w) (hc₀ : 0 < M.c₀)
    (hκ : 0 < M.κ) {θ : ℝ} (hθ : θ ≠ M.w ^ 2 * M.κ) :
    M.informationIndex θ < M.informationIndex (M.w ^ 2 * M.κ) := by
  rw [M.informationIndex_eq hw, M.informationIndex_eq hw (M.w ^ 2 * M.κ)]
  have hd : θ - M.w ^ 2 * M.κ ≠ 0 := sub_ne_zero.mpr hθ
  have hpos : 0 < (θ - M.w ^ 2 * M.κ) ^ 2 / (2 * M.w ^ 2) := by positivity
  have hlt : (M.w * M.κ) ^ 2 / 2 - M.κ * M.u - (θ - M.w ^ 2 * M.κ) ^ 2 / (2 * M.w ^ 2) <
      (M.w * M.κ) ^ 2 / 2 - M.κ * M.u - (M.w ^ 2 * M.κ - M.w ^ 2 * M.κ) ^ 2 / (2 * M.w ^ 2) := by
    rw [sub_self]
    linarith [show (0 : ℝ) ^ 2 / (2 * M.w ^ 2) = 0 by simp]
  have hK : 0 < M.κ ^ 2 * (M.b₀ / M.c₀) := by positivity
  have := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hlt) hK
  linarith

private lemma informationIndex_max (hw : 0 < M.w) :
    M.informationIndex (M.w ^ 2 * M.κ) =
      1 / M.w ^ 2 + M.κ ^ 2 * (M.b₀ / M.c₀) * exp ((M.w * M.κ) ^ 2 / 2 - M.κ * M.u) := by
  rw [M.informationIndex_eq hw]
  simp

end Model

/-- **Parameters of the multi-trait Darwinian population model.** For `n` traits: the birth
rate `b₀` at the trait vector `0` (the maximal birth rate when `b₀ > 0`), the competition
coefficient `c₀`, and for each trait `i` the width `w i` of the birth-rate profile, the trait
sensitivity `κ i` of competition and the reference trait `u i`. The fields are arbitrary real
numbers.

Kwessi's version, Section 3.2: one species with `n` traits `Θ = (θ₁, …, θₙ)` and a vector
`U = (u₁, …, uₙ)`, with the hypotheses (H1) `b(Θ) = b₀ exp(-∑ᵢ θᵢ²/(2wᵢ²))` is the joint
distribution of the independent traits `θᵢ`, each with mean `0` and variance `wᵢ²`, and (H2)
`c_U(Θ) = c₀ exp(-∑ᵢ κᵢ(θᵢ - uᵢ))`.

Source: E. Kwessi, "Information theory in a Darwinian evolution population dynamics model",
arXiv:2403.05044 (2024), Section 3.2, hypotheses H1 and H2. -/
structure MultiTraitModel (n : ℕ) where
  /-- The birth rate `b₀` at the trait vector `0` (the maximal birth rate when `b₀ > 0`). -/
  b₀ : ℝ
  /-- The competition coefficient `c₀`. -/
  c₀ : ℝ
  /-- The width `w i` of the birth-rate profile in trait `i`. -/
  w : Fin n → ℝ
  /-- The sensitivity `κ i` of competition to trait `i`. -/
  κ : Fin n → ℝ
  /-- The reference value `u i` of trait `i`. -/
  u : Fin n → ℝ

namespace MultiTraitModel

variable {n : ℕ} (N : MultiTraitModel n)

/-- **Birth–competition ratio of the multi-trait Darwinian population model.** The ratio
`Γ_U(Θ) = b(Θ) / c_U(Θ)` at the trait vector `Θ`, with the birth rate
`b(Θ) = b₀ exp(-∑ᵢ θᵢ² / (2 wᵢ²))` and the competition coefficient
`c_U(Θ) = c₀ exp(-∑ᵢ κᵢ (θᵢ - uᵢ))`, for arbitrary real parameters, with `x / 0` read as `0`.

Kwessi's version, Theorem 3.6: `Γ_U(Θ) = b(Θ)/c_U(Θ)`, with `b` and `c_U` as in (H1) and (H2).

Source: E. Kwessi, "Information theory in a Darwinian evolution population dynamics model",
arXiv:2403.05044 (2024), Section 3.2, hypotheses H1 and H2, and Theorem 3.6. -/
noncomputable def birthCompetitionRatio (Θ : Fin n → ℝ) : ℝ :=
  N.b₀ * exp (-∑ i, Θ i ^ 2 / (2 * N.w i ^ 2)) / (N.c₀ * exp (-∑ i, N.κ i * (Θ i - N.u i)))

/-- **Information index matrix of the multi-trait Darwinian population model.** The `n × n`
matrix `I(Θ) = diag(w₁⁻², …, wₙ⁻²) + Γ_U(Θ) κ κᵀ`, with entries `δᵢⱼ / wᵢ² + Γ_U(Θ) κᵢ κⱼ`,
where `Γ_U` is `birthCompetitionRatio`, for arbitrary real parameters, with `1 / 0` read as `0`.

Kwessi's version, Theorem 3.6: under (H1), (H2) and (H3), the last saying that the density of
`x_t` at `t = 1` is `G(x, Θ, U) = b(Θ) exp(-c_U(Θ) x)`, the matrix with diagonal entries
`1/wᵢ² + κᵢ² Γ_U(Θ)` and off-diagonal entries `κᵢ κⱼ Γ_U(Θ)`, which the source calls the
Fisher information matrix of the system (3.7).

Source: E. Kwessi, "Information theory in a Darwinian evolution population dynamics model",
arXiv:2403.05044 (2024), Theorem 3.6. -/
noncomputable def indexMatrix (Θ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal (fun i => 1 / N.w i ^ 2) + N.birthCompetitionRatio Θ • vecMulVec N.κ N.κ

private lemma indexMatrix_posDef (hb₀ : 0 < N.b₀) (hc₀ : 0 < N.c₀) (hw : ∀ i, N.w i ≠ 0)
    (Θ : Fin n → ℝ) : (N.indexMatrix Θ).PosDef := by
  have hΓ : 0 ≤ N.birthCompetitionRatio Θ := by
    unfold birthCompetitionRatio
    positivity
  refine Matrix.PosDef.add_posSemidef (Matrix.PosDef.diagonal ?_) ?_
  · intro i
    have := hw i
    positivity
  · have h := Matrix.posSemidef_vecMulVec_self_star N.κ
    rw [star_trivial] at h
    exact h.smul hΓ

end MultiTraitModel

/-- **Darwinian population model: equilibrium count and information index.** Let
`b₀, w, c₀, κ > 0`, `u` real and `σ ≠ 0` (the parameters of `M`); write `b`, `c_u`, `G`, `Γ_u`
and `I` for `birthRate`, `competition`, `fitness`, `birthCompetitionRatio` and
`informationIndex`; and put `ξ₁ = 1/κ² + 2w² ln b₀`, `θ₊ = -1/κ + √ξ₁`, `θ₋ = -1/κ - √ξ₁` and
`P(θ) = (θ / (κ w² c_u(θ)), θ)`. Let `E` be the set `nontrivialEquilibria` of fixed points
`(x, θ)` of `step` with `x ≠ 0`. Then:

1. `(x, θ) ∈ E` iff `x ≠ 0`, `G(x, θ) = 1` and `∂_θ ln G(x, θ) = 0`, where, as in `step`,
   `∂_θ ln G(x, θ)` is the derivative at `θ` of `θ' ↦ ln G(x, θ')`.
2. If `ξ₁ < 0`, then `E` is empty.
3. If `ξ₁ = 0`, then `E = {P(-1/κ)}`, which has exactly one element.
4. If `ξ₁ > 0` and `b₀ ≠ 1`, then `E = {P(θ₊), P(θ₋)}` with `θ₊ ≠ θ₋`, and `E` has exactly two
   elements.
5. If `b₀ = 1`, then `ξ₁ = 1/κ²`, `θ₊ = 0` with `P(θ₊) = (0, 0)`, `θ₋ = -2/κ`, and
   `E = {P(θ₋)}`, which has exactly one element.
6. Every `(x, θ) ∈ E` has `x = ln b(θ) / c_u(θ)` and `x = θ / (κ w² c_u(θ))`, and `x > 0` iff
   `θ > 0`.
7. If `ξ₁ ≥ 0`, then `θ₋ < 0`; every `(x, θ) ∈ E` with `θ = θ₋` has `x < 0`; and if `ξ₁ = 0`,
   every `(x, θ) ∈ E` has `x < 0`.
8. Some `(x, θ) ∈ E` has `x > 0` iff `b₀ > 1`; and if `b₀ > 1`, the elements of `E` with `x > 0`
   form the set `{P(θ₊)}`.

Let `ν` be Lebesgue measure on `(0, ∞)`, against which the integrals below are taken, and let
`q(θ, x) = c_u(θ) exp(-c_u(θ) x)`. Then:

9. `Γ_u(θ) = (b₀/c₀) exp(-θ²/(2w²) + κ(θ - u))` for every `θ`.
10. `I(θ) = 1/w² + κ² c_u(θ) ∫₀^∞ x G(x, θ) dx` for every `θ`.
11. `∫₀^∞ G(x, θ) dx = Γ_u(θ)` for every `θ`; and the measure with density `G(·, θ)` with
    respect to `ν` (`lawOf`) is a probability measure iff `Γ_u(θ) = 1`.
12. `G(x, θ) / Γ_u(θ) = q(θ, x)` for all `θ` and `x`; for every `θ`, the measure with density
    `q(θ, ·)` with respect to `ν` is a probability measure; the Fisher information of the
    family `q` with respect to `ν` (`fisherInformation`) is `κ²` at every `θ`, so no `θ₀` is a
    strict maximizer of it; and `I` is not that Fisher information, as a function of `θ`.
13. `-∫₀^∞ ∂²_θ ln G(x, θ) · G(x, θ) dx = (1/w² + κ²) Γ_u(θ)` for every `θ`, where `∂²_θ` is
    the second derivative in `θ`.
14. `I(θ) ≤ I(w²κ)` for every `θ`, with `I(θ) < I(w²κ)` for every `θ ≠ w²κ`, and
    `I(w²κ) = 1/w² + κ² (b₀/c₀) exp((wκ)²/2 - κu)`.
15. For every `n` and every `n`-trait model with `b₀ > 0`, `c₀ > 0` and `wᵢ ≠ 0` for every `i`,
    the index matrix `diag(w₁⁻², …, wₙ⁻²) + Γ_U(Θ) κ κᵀ` (`MultiTraitModel.indexMatrix`) is
    positive definite at every trait vector `Θ`.

Source: E. Kwessi, "Information theory in a Darwinian evolution population dynamics model",
arXiv:2403.05044 (2024). Item 1 is the fixed-point system (3.2) with its second equation
corrected: the source prints `1/b(θ) = c_u'(θ) x` for `b'(θ)/b(θ) = c_u'(θ) x`, which is
`∂_θ ln G(x, θ) = 0`. Items 2–4 and the first formula in item 6 are Proposition 3.3, which prints
`θ_*/(2w²)` for `θ_*²/(2w²)` in `x_*` and `√ξ₀` for `√ξ₁`, and cites system (3.7) for (3.1) in
its first case; item 5 corrects that proposition, which claims two nontrivial fixed points
whenever `ξ₁ > 0`. Item 10 is Theorem 3.1, which prints `ω` for `w`, with its proof in
Appendix A1, and item 9 is the expression for `Γ_u` inside the formula for `I` in Appendix A2.
Corollary 3.2 gives the maximizer `w²κ` and the value `I(w²κ)` of item 14. The matrix in item 15
is that of Theorem 3.6. The second formula in item 6, items 7, 8 and 11–13, the strict inequality
in item 14 and the positive definiteness in item 15 are derived here. -/
theorem Model.equilibria_and_informationIndex (M : Model) (hb₀ : 0 < M.b₀) (hw : 0 < M.w)
    (hc₀ : 0 < M.c₀) (hκ : 0 < M.κ) (hσ : M.σ ≠ 0) :
    let ξ₁ := 1 / M.κ ^ 2 + 2 * M.w ^ 2 * Real.log M.b₀
    let θp := -1 / M.κ + √ξ₁
    let θm := -1 / M.κ - √ξ₁
    let pt : ℝ → ℝ × ℝ := fun θ => (θ / (M.κ * M.w ^ 2 * M.competition θ), θ)
    let E := M.nontrivialEquilibria
    let ν : Measure ℝ := volume.restrict (Ioi 0)
    let q : ℝ → ℝ → ℝ := fun θ x => M.competition θ * exp (-(M.competition θ * x))
    ((∀ x θ, (x, θ) ∈ E ↔
        x ≠ 0 ∧ M.fitness x θ = 1 ∧ deriv (fun θ' => Real.log (M.fitness x θ')) θ = 0) ∧
      (ξ₁ < 0 → E = ∅) ∧
      (ξ₁ = 0 → E = {pt (-1 / M.κ)} ∧ E.ncard = 1) ∧
      (0 < ξ₁ → M.b₀ ≠ 1 → E = {pt θp, pt θm} ∧ θp ≠ θm ∧ E.ncard = 2) ∧
      (M.b₀ = 1 → ξ₁ = 1 / M.κ ^ 2 ∧ θp = 0 ∧ pt θp = (0, 0) ∧ θm = -2 / M.κ ∧ E = {pt θm} ∧
        E.ncard = 1) ∧
      (∀ p ∈ E, p.1 = Real.log (M.birthRate p.2) / M.competition p.2 ∧
        p.1 = p.2 / (M.κ * M.w ^ 2 * M.competition p.2) ∧ (0 < p.1 ↔ 0 < p.2)) ∧
      (0 ≤ ξ₁ → θm < 0) ∧ (∀ p ∈ E, p.2 = θm → p.1 < 0) ∧ (ξ₁ = 0 → ∀ p ∈ E, p.1 < 0) ∧
      ((∃ p ∈ E, 0 < p.1) ↔ 1 < M.b₀) ∧ (1 < M.b₀ → {p ∈ E | 0 < p.1} = {pt θp})) ∧
    ((∀ θ, M.birthCompetitionRatio θ =
        M.b₀ / M.c₀ * exp (-(θ ^ 2 / (2 * M.w ^ 2)) + M.κ * (θ - M.u))) ∧
      (∀ θ, M.informationIndex θ =
        1 / M.w ^ 2 + M.κ ^ 2 * M.competition θ * ∫ x in Ioi 0, x * M.fitness x θ) ∧
      (∀ θ, ∫ x in Ioi 0, M.fitness x θ = M.birthCompetitionRatio θ) ∧
      (∀ θ, IsProbabilityMeasure (lawOf ν (fun θ' x => M.fitness x θ') θ) ↔
        M.birthCompetitionRatio θ = 1) ∧
      (∀ θ x, M.fitness x θ / M.birthCompetitionRatio θ = q θ x) ∧
      (∀ θ, IsProbabilityMeasure (lawOf ν q θ)) ∧
      (∀ θ, fisherInformation ν q θ = M.κ ^ 2) ∧
      (¬∃ θ₀, ∀ θ, θ ≠ θ₀ → fisherInformation ν q θ < fisherInformation ν q θ₀) ∧
      M.informationIndex ≠ fisherInformation ν q ∧
      (∀ θ, -(∫ x in Ioi 0, deriv (deriv fun θ' => Real.log (M.fitness x θ')) θ *
          M.fitness x θ) = (1 / M.w ^ 2 + M.κ ^ 2) * M.birthCompetitionRatio θ) ∧
      (∀ θ, M.informationIndex θ ≤ M.informationIndex (M.w ^ 2 * M.κ)) ∧
      (∀ θ, θ ≠ M.w ^ 2 * M.κ → M.informationIndex θ < M.informationIndex (M.w ^ 2 * M.κ)) ∧
      M.informationIndex (M.w ^ 2 * M.κ) =
        1 / M.w ^ 2 + M.κ ^ 2 * (M.b₀ / M.c₀) * exp ((M.w * M.κ) ^ 2 / 2 - M.κ * M.u)) ∧
    (∀ (n : ℕ) (N : MultiTraitModel n), 0 < N.b₀ → 0 < N.c₀ → (∀ i, N.w i ≠ 0) →
      ∀ Θ, (N.indexMatrix Θ).PosDef) := by
  intro ξ₁ θp θm pt E ν q
  have hκ0 : M.κ ≠ 0 := hκ.ne'
  have hinvκ : 0 < 1 / M.κ := by positivity
  have hnd : -1 / M.κ = -(1 / M.κ) := neg_div M.κ 1
  have hmem : ∀ x θ, (x, θ) ∈ E ↔
      θ ≠ 0 ∧ (θ + 1 / M.κ) ^ 2 = ξ₁ ∧ x = θ / (M.κ * M.w ^ 2 * M.competition θ) :=
    M.mem_nontrivialEquilibria_iff hb₀ hw hc₀ hκ hσ
  have hpt : ∀ θ, θ ≠ 0 → (θ + 1 / M.κ) ^ 2 = ξ₁ → pt θ ∈ E :=
    fun θ h0 h1 => (hmem _ _).2 ⟨h0, h1, rfl⟩
  have hden : ∀ θ, 0 < M.κ * M.w ^ 2 * M.competition θ := fun θ => by
    have := M.competition_pos hc₀ θ
    positivity
  have hsign : ∀ θ, (0 < θ / (M.κ * M.w ^ 2 * M.competition θ) ↔ 0 < θ) :=
    fun θ => div_pos_iff_of_pos_right (hden θ)
  have hneg : ∀ θ, θ < 0 → θ / (M.κ * M.w ^ 2 * M.competition θ) < 0 :=
    fun θ h => div_neg_of_neg_of_pos h (hden θ)
  have hroots : 0 ≤ ξ₁ → ∀ θ, (θ + 1 / M.κ) ^ 2 = ξ₁ ↔ θ = θp ∨ θ = θm := by
    intro hξ θ
    rw [← Real.sq_sqrt hξ, sq_eq_sq_iff_eq_or_eq_neg]
    constructor
    · rintro (h | h)
      · left
        simp only [θp]
        linarith [hnd]
      · right
        simp only [θm]
        linarith [hnd]
    · rintro (h | h)
      · left
        rw [h]
        simp only [θp]
        ring
      · right
        rw [h]
        simp only [θm]
        ring
  -- `√ξ₁ ≥ 0` holds for every `ξ₁` (`Real.sqrt` is `0` on negative numbers); the statement
  -- uses `θ₋ < 0` only for `ξ₁ ≥ 0`.
  have hθm : θm < 0 := by
    have : 0 ≤ √ξ₁ := Real.sqrt_nonneg _
    simp only [θm]
    rw [neg_div]
    linarith
  have hθp_root : 0 ≤ ξ₁ → (θp + 1 / M.κ) ^ 2 = ξ₁ := fun hξ => (hroots hξ θp).2 (Or.inl rfl)
  have hlogb : M.b₀ = 1 ↔ Real.log M.b₀ = 0 :=
    ⟨fun h => by rw [h, Real.log_one], Real.eq_one_of_pos_of_log_eq_zero hb₀⟩
  have hθp0 : 0 ≤ ξ₁ → M.b₀ ≠ 1 → θp ≠ 0 := by
    intro hξ hb h0
    apply hb
    rw [hlogb]
    have h := hθp_root hξ
    rw [h0, zero_add] at h
    simp only [ξ₁] at h
    have hw2 : 0 < 2 * M.w ^ 2 := by positivity
    have : 2 * M.w ^ 2 * Real.log M.b₀ = 0 := by
      have : (1 / M.κ) ^ 2 = 1 / M.κ ^ 2 := by ring
      linarith
    exact (mul_eq_zero.mp this).resolve_left hw2.ne'
  have hbig : 1 < M.b₀ → 0 ≤ ξ₁ ∧ 0 < θp := by
    intro hb
    have hlog : 0 < Real.log M.b₀ := Real.log_pos hb
    have hξ : 1 / M.κ ^ 2 < ξ₁ := by
      simp only [ξ₁]
      have : 0 < 2 * M.w ^ 2 * Real.log M.b₀ := by positivity
      linarith
    refine ⟨le_trans (by positivity) hξ.le, ?_⟩
    have : 1 / M.κ < √ξ₁ := by
      rw [Real.lt_sqrt hinvκ.le]
      calc (1 / M.κ) ^ 2 = 1 / M.κ ^ 2 := by ring
        _ < ξ₁ := hξ
    simp only [θp]
    rw [neg_div]
    linarith
  have hEroots : 0 ≤ ξ₁ → ∀ p, p ∈ E ↔ p.2 ≠ 0 ∧ (p.2 = θp ∨ p.2 = θm) ∧ p = pt p.2 := by
    intro hξ ⟨x, θ⟩
    rw [hmem, hroots hξ]
    simp only [pt, Prod.mk.injEq, and_true]
  have hFI : ∀ θ, fisherInformation ν q θ = M.κ ^ 2 := by
    intro θ
    have hc := (M.competition_pos hc₀ θ).ne'
    rw [fisherInformation_exponential (M.hasDerivAt_competition θ) (M.competition_pos hc₀ θ)]
    field_simp
  refine ⟨⟨fun x θ => M.mem_nontrivialEquilibria_iff_fitness hσ x θ, ?_, ?_, ?_, ?_, ?_,
    fun _ => hθm, ?_, ?_, ?_, ?_⟩, ⟨M.birthCompetitionRatio_eq, ?_, M.integral_fitness hc₀, ?_,
    ?_, ?_, hFI, ?_, ?_, M.integral_deriv_deriv_log_fitness hb₀ hc₀, ?_,
    fun θ hθ => M.informationIndex_lt hb₀ hw hc₀ hκ hθ, M.informationIndex_max hw⟩,
    fun n N h1 h2 h3 Θ => N.indexMatrix_posDef h1 h2 h3 Θ⟩
  -- ξ₁ < 0: no nontrivial equilibrium
  · intro hξ
    ext ⟨x, θ⟩
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hp
    obtain ⟨-, h1, -⟩ := (hmem x θ).1 hp
    nlinarith [sq_nonneg (θ + 1 / M.κ)]
  -- ξ₁ = 0: exactly one
  · intro hξ
    have hset : E = {pt (-1 / M.κ)} := by
      ext ⟨x, θ⟩
      rw [hEroots hξ.ge, Set.mem_singleton_iff]
      have hp : θp = -1 / M.κ := by simp [θp, hξ]
      have hm : θm = -1 / M.κ := by simp [θm, hξ]
      rw [hp, hm, or_self]
      constructor
      · rintro ⟨-, h, hx⟩
        rw [hx, h]
      · intro h
        have h2 : θ = -1 / M.κ := congrArg Prod.snd h
        refine ⟨?_, h2, ?_⟩
        · rw [h2, neg_div]
          exact neg_ne_zero.mpr hinvκ.ne'
        · rw [h]
    exact ⟨hset, by rw [hset, Set.ncard_singleton]⟩
  -- 0 < ξ₁ and b₀ ≠ 1: two
  · intro hξ hb
    have hpm : θp ≠ θm := by
      have : 0 < √ξ₁ := Real.sqrt_pos.mpr hξ
      simp only [θp, θm]
      intro h
      linarith
    have hset : E = {pt θp, pt θm} := by
      ext ⟨x, θ⟩
      rw [hEroots hξ.le, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨-, h | h, hx⟩
        · left
          rw [hx, h]
        · right
          rw [hx, h]
      · rintro (h | h)
        · have h2 : θ = θp := congrArg Prod.snd h
          refine ⟨?_, Or.inl h2, ?_⟩
          · rw [h2]
            exact hθp0 hξ.le hb
          · rw [h]
        · have h2 : θ = θm := congrArg Prod.snd h
          refine ⟨?_, Or.inr h2, ?_⟩
          · rw [h2]
            exact hθm.ne
          · rw [h]
    refine ⟨hset, hpm, ?_⟩
    rw [hset, Set.ncard_pair]
    intro h
    exact hpm (congrArg Prod.snd h)
  -- b₀ = 1: one
  · intro hb
    have hξ : ξ₁ = 1 / M.κ ^ 2 := by
      simp only [ξ₁, hb, Real.log_one, mul_zero, add_zero]
    have hsq : √ξ₁ = 1 / M.κ := by
      rw [hξ, show 1 / M.κ ^ 2 = (1 / M.κ) ^ 2 by ring, Real.sqrt_sq hinvκ.le]
    have hp : θp = 0 := by
      simp only [θp]
      rw [hsq, neg_div]
      ring
    have hm : θm = -2 / M.κ := by
      simp only [θm]
      rw [hsq]
      ring
    have hset : E = {pt θm} := by
      ext ⟨x, θ⟩
      rw [hEroots (by rw [hξ]; positivity), Set.mem_singleton_iff]
      constructor
      · rintro ⟨h0, h | h, hx⟩
        · exact absurd (h.trans hp) h0
        · rw [hx, h]
      · intro h
        have h2 : θ = θm := congrArg Prod.snd h
        refine ⟨?_, Or.inr h2, ?_⟩
        · rw [h2]
          exact hθm.ne
        · rw [h]
    exact ⟨hξ, hp, by simp [pt, hp], hm, hset, by rw [hset, Set.ncard_singleton]⟩
  -- the two formulas for x and its sign
  · rintro ⟨x, θ⟩ hp
    obtain ⟨h0, h1, hx⟩ := (hmem x θ).1 hp
    refine ⟨?_, hx, ?_⟩
    · have hc := (M.competition_pos hc₀ θ).ne'
      rw [hx, M.log_birthRate hb₀]
      simp only [ξ₁] at h1
      field_simp
      field_simp at h1
      apply mul_left_cancel₀ hκ0
      linear_combination h1
    · rw [hx]
      exact hsign θ
  -- the equilibrium at θ₋ has negative density
  · rintro ⟨x, θ⟩ hp hθ
    obtain ⟨-, -, hx⟩ := (hmem x θ).1 hp
    simp only at hθ ⊢
    rw [hx]
    exact hneg θ (hθ ▸ hθm)
  -- for ξ₁ = 0 the equilibrium has negative density
  · intro hξ ⟨x, θ⟩ hp
    obtain ⟨-, h1, hx⟩ := (hmem x θ).1 hp
    have hθ : θ = -1 / M.κ := by
      rw [hξ] at h1
      have := pow_eq_zero_iff (n := 2) (two_ne_zero) |>.mp h1
      rw [neg_div]
      linarith
    simp only
    rw [hx]
    apply hneg
    rw [hθ, neg_div]
    exact neg_neg_of_pos hinvκ
  -- a positive equilibrium exists iff b₀ > 1
  · constructor
    · rintro ⟨⟨x, θ⟩, hp, hx0⟩
      obtain ⟨-, h1, hx⟩ := (hmem x θ).1 hp
      have hθ : 0 < θ := by
        rw [hx] at hx0
        exact (hsign θ).1 hx0
      rw [← Real.log_pos_iff hb₀.le]
      simp only [ξ₁] at h1
      have hw2 : 0 < 2 * M.w ^ 2 := by positivity
      have h3 : 0 < 2 * M.w ^ 2 * Real.log M.b₀ := by
        have : (θ + 1 / M.κ) ^ 2 = θ ^ 2 + 2 * θ * (1 / M.κ) + 1 / M.κ ^ 2 := by ring
        nlinarith
      exact pos_of_mul_pos_right h3 hw2.le
    · intro hb
      obtain ⟨hξ0, hθp⟩ := hbig hb
      exact ⟨pt θp, hpt θp hθp.ne' (hθp_root hξ0), (hsign θp).2 hθp⟩
  -- uniqueness of the positive equilibrium
  · intro hb
    obtain ⟨hξ0, hθp⟩ := hbig hb
    ext ⟨x, θ⟩
    simp only [Set.mem_sep_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hp, hx0⟩
      rw [hEroots hξ0] at hp
      obtain ⟨-, h | h, hx⟩ := hp
      · rw [hx]
        simp only at h ⊢
        rw [h]
      · exfalso
        have hx1 : x = θ / (M.κ * M.w ^ 2 * M.competition θ) := congrArg Prod.fst hx
        simp only at h
        rw [hx1, h] at hx0
        exact absurd hx0 (hneg θm hθm).not_gt
    · intro h
      have hx1 : x = θp / (M.κ * M.w ^ 2 * M.competition θp) := congrArg Prod.fst h
      refine ⟨?_, ?_⟩
      · rw [h]
        exact hpt θp hθp.ne' (hθp_root hξ0)
      · rw [hx1]
        exact (hsign θp).2 hθp
  -- the information index as the source's integral expression
  · intro θ
    have hc := (M.competition_pos hc₀ θ).ne'
    rw [M.integral_mul_fitness hc₀, informationIndex]
    field_simp
  -- G(·, θ) is a probability density iff Γ_u(θ) = 1
  · intro θ
    rw [isProbabilityMeasure_iff, lawOf, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal (M.integrableOn_fitness hc₀ θ)
        (ae_of_all _ fun x => (M.fitness_pos hb₀ x θ).le), ENNReal.ofReal_eq_one,
      M.integral_fitness hc₀]
  -- the normalized density
  · intro θ x
    have hb := (M.birthRate_pos hb₀ θ).ne'
    have hc := (M.competition_pos hc₀ θ).ne'
    simp only [q, fitness, birthCompetitionRatio]
    field_simp
  -- the normalized density is a probability density
  · intro θ
    change IsProbabilityMeasure (lawOf (volume.restrict (Ioi 0))
      (fun θ x => M.competition θ * exp (-(M.competition θ * x))) θ)
    rw [lawOf_exponential_eq_expMeasure]
    exact ProbabilityTheory.isProbabilityMeasure_expMeasure (M.competition_pos hc₀ θ)
  -- no strict maximizer
  · rintro ⟨θ₀, h⟩
    have := h (θ₀ + 1) (by linarith)
    rw [hFI, hFI] at this
    exact lt_irrefl _ this
  -- the index is not the Fisher information of the normalized law
  · intro h
    have h1 := congrFun h 0
    have h2 := congrFun h (M.w ^ 2 * M.κ)
    have h0 : (0 : ℝ) ≠ M.w ^ 2 * M.κ := by
      have : 0 < M.w ^ 2 * M.κ := by positivity
      exact this.ne
    have := M.informationIndex_lt hb₀ hw hc₀ hκ h0
    rw [h1, h2, hFI, hFI] at this
    exact lt_irrefl _ this
  -- the maximum
  · intro θ
    rcases eq_or_ne θ (M.w ^ 2 * M.κ) with h | h
    · rw [h]
    · exact (M.informationIndex_lt hb₀ hw hc₀ hκ h).le

end Domains.Biology.Ecology.DarwinianTraitDynamics
