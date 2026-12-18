/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.DelayEquilibriumStability
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# A threshold-delay COVID-19 model with demography

Qesmi and Hammoumi (2021, Section 1.7.2 of the preprint) model susceptible `S`, asymptomatic
infectious `A` and unreported symptomatic `I_u` individuals with recruitment `π_S`, natural death
rate `d_S`, transmission rate `α`, population size `N`, exit rate `δ` from `A`, progression rate
`δ₁` from `A` to `I_u`, recovery rate `μ`, disease death rate `d` and death rate `η` during the
latency period. A newly exposed individual becomes infectious once it has accumulated a threshold
viral load, which takes the time `σ(t) = τ(A(t) + I_u(t))` for a threshold-delay function `τ ≥ 0`:

  `S'(t) = π_S - α S(t) (A(t) + I_u(t)) / N - d_S S(t)`,
  `A'(t) = α e^{-η σ(t)} S(t - σ(t)) (A(t - σ(t)) + I_u(t - σ(t))) / N - (δ + d_S) A(t)`,
  `I_u'(t) = δ₁ A(t) - (μ + d + d_S) I_u(t)`.

With `k = (μ + d + δ₁ + d_S) / (μ + d + d_S)` and `ν(y) = τ(k y)`, the `A`-components of the
endemic equilibria are the roots `y > 0` of `χ(y) = κ` (`isEquilibrium_iff`), where

  `χ(y) = π_S α e^{-η ν(y)} (μ + d + δ₁ + d_S) / (α k y / N + d_S)`,
  `κ = N (δ + d_S) (μ + d + d_S)`,

and `χ(0) = R_c κ` for the control reproduction number `R_c` (`chi_zero`). For `y ≥ 0` the sign of
`χ'(y)` is that of `-W(y)`, `W(y) = η ν'(y) (α k y / N + d_S) + α k / N` (`hasDerivAt_chi`).

The preprint prints the right-hand side of `χ(Ã) = κ` as `δ N (μ + d + d_S)`, and as
`δ N (μ + d)` in its Proposition 2, and the factor of `R_c` in `χ(0)` as `δ N (μ + d + d_S)`. The
value `κ` above is the one its equilibrium equations give (`isEquilibrium_iff`), and with it
`χ(0) = R_c κ` holds for the preprint's formula for `R_c` (`chi_zero`).

## Main definitions

* `Params`, `Params.Admissible`: the parameters and their standing assumptions.
* `Params.IsSolution`: solutions of the model, with any continuous history on `(-∞, 0]`.
* `Params.IsEquilibrium`: equilibria (constant solutions, `isSolution_const_iff`).
* `Params.k`, `Params.chi`, `Params.kappa`, `Params.W`, `Params.controlReproductionNumber`.
* `Params.IsStable`, `Params.IsLocallyAsymptoticallyStable`: stability of an equilibrium, as
  `MathlibExt.Dynamics.DelayEquilibriumStability` defines it for the model's solutions.

## Main results (Proposition 2 of the preprint)

* `isSolution_const_iff`, `isEquilibrium_diseaseFree`: the disease-free equilibrium
  `(π_S / d_S, 0, 0)`.
* `isEquilibrium_iff`: an equilibrium with `A > 0` is `I_u = δ₁ A / (μ + d + d_S)`,
  `S = π_S / (α k A / N + d_S)` with `χ(A) = κ`.
* `chi_zero`, `tendsto_chi_atTop`, `hasDerivAt_chi`: `χ(0) = R_c κ`, `χ → 0`, and
  `χ' = -(positive) W`.
* `not_exists_endemic_of_le_one`, `existsUnique_endemic_of_one_lt`: if `W > 0` on `(0, ∞)`, there
  is no endemic equilibrium for `R_c ≤ 1` and exactly one for `R_c > 1`.
* `exists_two_endemic`: if `R_c < 1` and `χ(A*) > κ` for some `A* > 0`, there are at least two
  endemic equilibria.
* `not_exists_endemic_of_chi_lt`: if `χ < κ` on `(0, ∞)`, there is none.
* `existsUnique_endemic_near_threshold`: if `R_c = 1` and `W > 0` on `(0, ∞)`, then for every
  transmission rate above `α` and close enough to it there is exactly one endemic equilibrium.

## References

* R. Qesmi and A. Hammoumi, "Lifting lockdown control measure assessment: from finite- to
  infinite-dimensional epidemic models for Covid-19", in *Analysis of Infectious Disease Problems
  (Covid-19) and Their Global Impact*, Infosys Science Foundation Series, Springer, Singapore
  (2021), 159–190, doi:10.1007/978-981-16-2450-6_9; preprint arXiv:2012.05998v1, Section 1.7.2
  (system (1.27), Proposition 2, Theorems 3–5). Section and statement numbers here are the
  preprint's.
-/

@[expose] public section

open Real Set Filter
open scoped Topology
open MathlibExt.Dynamics.DelayEquilibriumStability

namespace Domains.Biology.Epidemiology.ThresholdDelayEpidemic

/-- **Threshold-delay COVID-19 model: parameters.** The parameters of the threshold-delay
COVID-19 model with demography of Qesmi and Hammoumi (2021): recruitment `piS` (`π_S`), natural
death rate `dS` (`d_S`), transmission rate `α`, population size `N`, exit rate `δ` from the
asymptomatic class `A`, progression rate `δ₁` from `A` to the unreported symptomatic class `I_u`,
recovery rate `μ`, disease death rate `d`, death rate `η` during the latency period, and the
threshold-delay function `τ`, so that the latency period at time `t` is `τ(A(t) + I_u(t))`.

Source: R. Qesmi and A. Hammoumi, "Lifting lockdown control measure assessment: from finite- to
infinite-dimensional epidemic models for Covid-19", Infosys Science Foundation Series, Springer
(2021), 159–190, doi:10.1007/978-981-16-2450-6_9 (arXiv:2012.05998, system (1.27)). -/
structure Params where
  /-- Recruitment `π_S`. -/
  piS : ℝ
  /-- Natural death rate `d_S`. -/
  dS : ℝ
  /-- Transmission rate. -/
  α : ℝ
  /-- Population size. -/
  N : ℝ
  /-- Exit rate from the asymptomatic class. -/
  δ : ℝ
  /-- Progression rate from the asymptomatic to the unreported symptomatic class. -/
  δ₁ : ℝ
  /-- Recovery rate. -/
  μ : ℝ
  /-- Disease death rate. -/
  d : ℝ
  /-- Death rate during the latency period. -/
  η : ℝ
  /-- Threshold-delay function: the latency period when `A + I_u = x` is `τ x`. -/
  τ : ℝ → ℝ

namespace Params

variable (p : Params)

/-- **Threshold-delay COVID-19 model: standing assumptions.** The parameters are admissible:
`π_S, d_S, α, N > 0`; `δ, δ₁, μ, d, η ≥ 0`; and the threshold-delay function `τ` is nonnegative and
continuously differentiable on `ℝ`.

Source: R. Qesmi and A. Hammoumi, "Lifting lockdown control measure assessment: from finite- to
infinite-dimensional epidemic models for Covid-19", Infosys Science Foundation Series, Springer
(2021), 159–190, doi:10.1007/978-981-16-2450-6_9 (arXiv:2012.05998, Sections 1.6 and 1.7.2, which
take the rates positive and `τ` decreasing; these assumptions do not require either). -/
structure Admissible : Prop where
  piS_pos : 0 < p.piS
  dS_pos : 0 < p.dS
  α_pos : 0 < p.α
  N_pos : 0 < p.N
  δ_nonneg : 0 ≤ p.δ
  δ₁_nonneg : 0 ≤ p.δ₁
  μ_nonneg : 0 ≤ p.μ
  d_nonneg : 0 ≤ p.d
  η_nonneg : 0 ≤ p.η
  τ_nonneg : ∀ x, 0 ≤ p.τ x
  contDiff_τ : ContDiff ℝ 1 p.τ

/-- **Threshold-delay COVID-19 model: solutions.** `(S, A, I)` solves the threshold-delay model
with history `(S, A, I)` on `(-∞, 0]`: the three functions are continuous on `ℝ`, and at every
`t ≥ 0` their right derivatives are, with the latency period `σ(t) = τ(A(t) + I(t))`,
`S'(t) = π_S - α S(t) (A(t) + I(t)) / N - d_S S(t)`,
`A'(t) = α e^{-η σ(t)} S(t - σ(t)) (A(t - σ(t)) + I(t - σ(t))) / N - (δ + d_S) A(t)` and
`I'(t) = δ₁ A(t) - (μ + d + d_S) I(t)`. Here `I` is the unreported symptomatic class `I_u`.

Source: R. Qesmi and A. Hammoumi, "Lifting lockdown control measure assessment: from finite- to
infinite-dimensional epidemic models for Covid-19", Infosys Science Foundation Series, Springer
(2021), 159–190, doi:10.1007/978-981-16-2450-6_9 (arXiv:2012.05998, system (1.27), with the
factor `1 / N` of its equilibrium equations in the equation for `A`). -/
structure IsSolution (S A I : ℝ → ℝ) : Prop where
  continuous_S : Continuous S
  continuous_A : Continuous A
  continuous_I : Continuous I
  hasDerivWithinAt_S : ∀ t, 0 ≤ t →
    HasDerivWithinAt S (p.piS - p.α * S t * (A t + I t) / p.N - p.dS * S t) (Ici t) t
  hasDerivWithinAt_A : ∀ t, 0 ≤ t →
    HasDerivWithinAt A (p.α * exp (-(p.η * p.τ (A t + I t))) * S (t - p.τ (A t + I t)) *
      (A (t - p.τ (A t + I t)) + I (t - p.τ (A t + I t))) / p.N - (p.δ + p.dS) * A t) (Ici t) t
  hasDerivWithinAt_I : ∀ t, 0 ≤ t →
    HasDerivWithinAt I (p.δ₁ * A t - (p.μ + p.d + p.dS) * I t) (Ici t) t

/-- **Threshold-delay COVID-19 model: equilibria.** `(S, A, I)` is an equilibrium of the
threshold-delay model: the right-hand sides of `IsSolution` vanish at the constant state,
`π_S - α S (A + I) / N - d_S S = 0`, `α e^{-η τ(A + I)} S (A + I) / N - (δ + d_S) A = 0` and
`δ₁ A - (μ + d + d_S) I = 0`. These are the constant solutions (`isSolution_const_iff`); an
equilibrium with `A > 0` is endemic.

Source: R. Qesmi and A. Hammoumi, "Lifting lockdown control measure assessment: from finite- to
infinite-dimensional epidemic models for Covid-19", Infosys Science Foundation Series, Springer
(2021), 159–190, doi:10.1007/978-981-16-2450-6_9 (arXiv:2012.05998, Section 1.7.2,
"Equilibria"). -/
def IsEquilibrium (S A I : ℝ) : Prop :=
  p.piS - p.α * S * (A + I) / p.N - p.dS * S = 0 ∧
    p.α * exp (-(p.η * p.τ (A + I))) * S * (A + I) / p.N - (p.δ + p.dS) * A = 0 ∧
    p.δ₁ * A - (p.μ + p.d + p.dS) * I = 0

/-- **Threshold-delay COVID-19 model: infectious ratio.**
`k = (μ + d + δ₁ + d_S) / (μ + d + d_S)`. For admissible parameters, an equilibrium with `A > 0`
has `I_u = δ₁ A / (μ + d + d_S)` (`isEquilibrium_iff`), that is, `A + I_u = k A`.

Source: R. Qesmi and A. Hammoumi, "Lifting lockdown control measure assessment: from finite- to
infinite-dimensional epidemic models for Covid-19", Infosys Science Foundation Series, Springer
(2021), 159–190, doi:10.1007/978-981-16-2450-6_9 (arXiv:2012.05998, Section 1.7.2,
"Equilibria"). -/
noncomputable def k : ℝ :=
  (p.μ + p.d + p.δ₁ + p.dS) / (p.μ + p.d + p.dS)

/-- **Threshold-delay COVID-19 model: endemic equilibrium function.**
`χ(y) = π_S α e^{-η ν(y)} (μ + d + δ₁ + d_S) / (α k y / N + d_S)` with `ν(y) = τ(k y)`. For
admissible parameters: given `A > 0`, there is an equilibrium with this `A` exactly when
`χ(A) = κ` (`isEquilibrium_iff`); `χ(0) = R_c κ` (`chi_zero`); `χ(y) → 0` as `y → ∞`
(`tendsto_chi_atTop`); and `χ'(y)` has the sign of `-W(y)` for `y ≥ 0` (`hasDerivAt_chi`).

Source: R. Qesmi and A. Hammoumi, "Lifting lockdown control measure assessment: from finite- to
infinite-dimensional epidemic models for Covid-19", Infosys Science Foundation Series, Springer
(2021), 159–190, doi:10.1007/978-981-16-2450-6_9 (arXiv:2012.05998, Section 1.7.2,
"Equilibria"). -/
noncomputable def chi (y : ℝ) : ℝ :=
  p.piS * p.α * exp (-(p.η * p.τ (p.k * y))) * (p.μ + p.d + p.δ₁ + p.dS) /
    (p.α * p.k * y / p.N + p.dS)

/-- **Threshold-delay COVID-19 model: endemic level.** `κ = N (δ + d_S) (μ + d + d_S)`. For
admissible parameters it is the value of `χ` at the `A`-component of every equilibrium with
`A > 0` (`isEquilibrium_iff`).

Source: R. Qesmi and A. Hammoumi, "Lifting lockdown control measure assessment: from finite- to
infinite-dimensional epidemic models for Covid-19", Infosys Science Foundation Series, Springer
(2021), 159–190, doi:10.1007/978-981-16-2450-6_9 (arXiv:2012.05998, Section 1.7.2, "Equilibria",
which prints it as `δ N (μ + d + d_S)`). -/
noncomputable def kappa : ℝ :=
  p.N * (p.δ + p.dS) * (p.μ + p.d + p.dS)

/-- **Threshold-delay COVID-19 model: slope factor.**
`W(y) = η ν'(y) (α k y / N + d_S) + α k / N` with `ν(y) = τ(k y)`; for admissible parameters and
`y ≥ 0`, `χ'(y)` is a negative multiple of `W(y)` (`hasDerivAt_chi`).

Source: R. Qesmi and A. Hammoumi, "Lifting lockdown control measure assessment: from finite- to
infinite-dimensional epidemic models for Covid-19", Infosys Science Foundation Series, Springer
(2021), 159–190, doi:10.1007/978-981-16-2450-6_9 (arXiv:2012.05998, Section 1.7.2,
"Equilibria"). -/
noncomputable def W (y : ℝ) : ℝ :=
  p.η * deriv (fun z => p.τ (p.k * z)) y * (p.α * p.k * y / p.N + p.dS) + p.α * p.k / p.N

/-- **Threshold-delay COVID-19 model: control reproduction number.**
`R_c = π_S α e^{-η τ(0)} / (N d_S) · (1 / (δ + d_S) + δ₁ / ((δ + d_S) (μ + d + d_S)))`; for
admissible parameters, `χ(0) = R_c κ` (`chi_zero`).

Source: R. Qesmi and A. Hammoumi, "Lifting lockdown control measure assessment: from finite- to
infinite-dimensional epidemic models for Covid-19", Infosys Science Foundation Series, Springer
(2021), 159–190, doi:10.1007/978-981-16-2450-6_9 (arXiv:2012.05998, Section 1.7.2, "Control
Thresholds", where `ν(0) = τ(0)`). -/
noncomputable def controlReproductionNumber : ℝ :=
  p.piS * p.α * exp (-(p.η * p.τ 0)) / (p.N * p.dS) *
    (1 / (p.δ + p.dS) + p.δ₁ / ((p.δ + p.dS) * (p.μ + p.d + p.dS)))

/-- **Threshold-delay COVID-19 model: Lyapunov stability.** The equilibrium `(S, A, I)` is
Lyapunov stable for the threshold-delay model: for every `ε > 0` there is `δ > 0` such that every
solution (`IsSolution`) whose history on `(-∞, 0]` stays within `δ` of `(S, A, I)` in each
component stays within `ε` of it in each component for all `t ≥ 0`
(`MathlibExt.Dynamics.DelayEquilibriumStability.IsLyapunovStable` on `ℝ × ℝ × ℝ`). An
equilibrium that is not stable is unstable.

Source: R. Qesmi and A. Hammoumi, "Lifting lockdown control measure assessment: from finite- to
infinite-dimensional epidemic models for Covid-19", Infosys Science Foundation Series, Springer
(2021), 159–190, doi:10.1007/978-981-16-2450-6_9 (arXiv:2012.05998, Section 1.7.2,
"Bifurcations"). -/
def IsStable (S A I : ℝ) : Prop :=
  IsLyapunovStable
    (fun x : ℝ → ℝ × ℝ × ℝ =>
      p.IsSolution (fun t => (x t).1) (fun t => (x t).2.1) (fun t => (x t).2.2)) (S, A, I)

/-- **Threshold-delay COVID-19 model: local asymptotic stability.** The equilibrium `(S, A, I)`
is locally asymptotically stable for the threshold-delay model: it is Lyapunov stable
(`IsStable`), and there is `δ > 0` such that every solution (`IsSolution`) whose history on
`(-∞, 0]` stays within `δ` of `(S, A, I)` in each component converges to it as `t → ∞`
(`MathlibExt.Dynamics.DelayEquilibriumStability.IsLocallyAsymptoticallyStable` on `ℝ × ℝ × ℝ`).

Source: R. Qesmi and A. Hammoumi, "Lifting lockdown control measure assessment: from finite- to
infinite-dimensional epidemic models for Covid-19", Infosys Science Foundation Series, Springer
(2021), 159–190, doi:10.1007/978-981-16-2450-6_9 (arXiv:2012.05998, Section 1.7.2,
"Bifurcations"). -/
def IsLocallyAsymptoticallyStable (S A I : ℝ) : Prop :=
  MathlibExt.Dynamics.DelayEquilibriumStability.IsLocallyAsymptoticallyStable
    (fun x : ℝ → ℝ × ℝ × ℝ =>
      p.IsSolution (fun t => (x t).1) (fun t => (x t).2.1) (fun t => (x t).2.2)) (S, A, I)

/-! ### Equilibria -/

variable {p}

-- The constant solutions are exactly the equilibria.
theorem isSolution_const_iff (S A I : ℝ) :
    p.IsSolution (fun _ => S) (fun _ => A) (fun _ => I) ↔ p.IsEquilibrium S A I := by
  constructor
  · intro h
    have hu : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) 0 := uniqueDiffWithinAt_Ici 0
    have h1 := hu.eq_deriv _ (h.hasDerivWithinAt_S 0 le_rfl) (hasDerivWithinAt_const _ _ S)
    have h2 := hu.eq_deriv _ (h.hasDerivWithinAt_A 0 le_rfl) (hasDerivWithinAt_const _ _ A)
    have h3 := hu.eq_deriv _ (h.hasDerivWithinAt_I 0 le_rfl) (hasDerivWithinAt_const _ _ I)
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨continuous_const, continuous_const, continuous_const, fun t _ => ?_, fun t _ => ?_,
      fun t _ => ?_⟩
    · rw [h1]; exact hasDerivWithinAt_const _ _ _
    · rw [h2]; exact hasDerivWithinAt_const _ _ _
    · rw [h3]; exact hasDerivWithinAt_const _ _ _

-- The disease-free equilibrium `(π_S / d_S, 0, 0)`.
theorem isEquilibrium_diseaseFree (hp : p.Admissible) : p.IsEquilibrium (p.piS / p.dS) 0 0 := by
  have hd := hp.dS_pos.ne'
  refine ⟨?_, ?_, ?_⟩
  · field_simp; ring
  · simp
  · simp

theorem k_pos (hp : p.Admissible) : 0 < p.k := by
  have := hp.dS_pos; have := hp.μ_nonneg; have := hp.d_nonneg; have := hp.δ₁_nonneg
  unfold k; positivity

theorem kappa_pos (hp : p.Admissible) : 0 < p.kappa := by
  have := hp.dS_pos; have := hp.μ_nonneg; have := hp.d_nonneg; have := hp.δ_nonneg
  have := hp.N_pos
  unfold kappa; positivity

-- The denominator of `χ` is positive on `[0, ∞)`.
theorem denom_pos (hp : p.Admissible) {y : ℝ} (hy : 0 ≤ y) : 0 < p.α * p.k * y / p.N + p.dS := by
  have := hp.α_pos; have := hp.N_pos; have := hp.dS_pos; have := k_pos hp
  positivity

-- An equilibrium with `A > 0`: `I = δ₁ A / (μ + d + d_S)`, `S = π_S / (α k A / N + d_S)` and
-- `χ(A) = κ`.
theorem isEquilibrium_iff (hp : p.Admissible) {S A I : ℝ} (hA : 0 < A) :
    p.IsEquilibrium S A I ↔ I = p.δ₁ * A / (p.μ + p.d + p.dS) ∧
      S = p.piS / (p.α * p.k * A / p.N + p.dS) ∧ p.chi A = p.kappa := by
  have hb : p.μ + p.d + p.dS ≠ 0 := by
    have := hp.dS_pos; have := hp.μ_nonneg; have := hp.d_nonneg; linarith
  have hN : p.N ≠ 0 := hp.N_pos.ne'
  have hD : p.α * p.k * A / p.N + p.dS ≠ 0 := (denom_pos hp hA.le).ne'
  have hk : p.k * (p.μ + p.d + p.dS) = p.μ + p.d + p.δ₁ + p.dS := by
    unfold k; exact div_mul_cancel₀ _ hb
  have hkA : ∀ I, I = p.δ₁ * A / (p.μ + p.d + p.dS) → A + I = p.k * A := by
    intro I hI
    rw [hI]
    unfold k
    field_simp
    ring
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hI : I = p.δ₁ * A / (p.μ + p.d + p.dS) := by rw [eq_div_iff hb]; linarith
    have hAI := hkA I hI
    rw [hAI] at h1 h2
    have hSD : S * (p.α * p.k * A / p.N + p.dS) = p.piS := by
      have : S * (p.α * p.k * A / p.N + p.dS) = p.α * S * (p.k * A) / p.N + p.dS * S := by ring
      linarith
    have h2' : p.α * exp (-(p.η * p.τ (p.k * A))) * S * (p.k * A) = (p.δ + p.dS) * A * p.N := by
      rw [sub_eq_zero, div_eq_iff hN] at h2
      exact h2
    have key : p.α * exp (-(p.η * p.τ (p.k * A))) * S * p.k = (p.δ + p.dS) * p.N := by
      refine mul_left_cancel₀ hA.ne' ?_
      linear_combination h2'
    refine ⟨hI, by rw [eq_div_iff hD]; exact hSD, ?_⟩
    unfold chi kappa
    rw [div_eq_iff hD]
    linear_combination (-(p.α * exp (-(p.η * p.τ (p.k * A))) * (p.μ + p.d + p.δ₁ + p.dS))) * hSD +
      ((p.α * p.k * A / p.N + p.dS) * (p.μ + p.d + p.dS)) * key -
      ((p.α * p.k * A / p.N + p.dS) * p.α * exp (-(p.η * p.τ (p.k * A))) * S) * hk
  · rintro ⟨hI, hS, hχ⟩
    have hAI := hkA I hI
    have hSD : S * (p.α * p.k * A / p.N + p.dS) = p.piS := by rw [hS, div_mul_cancel₀ _ hD]
    unfold chi kappa at hχ
    rw [div_eq_iff hD] at hχ
    have key2 : p.piS * p.α * exp (-(p.η * p.τ (p.k * A))) * p.k =
        p.N * (p.δ + p.dS) * (p.α * p.k * A / p.N + p.dS) := by
      refine mul_left_cancel₀ hb ?_
      linear_combination hχ + (p.piS * p.α * exp (-(p.η * p.τ (p.k * A)))) * hk
    have key3 : S * p.α * exp (-(p.η * p.τ (p.k * A))) * p.k = p.N * (p.δ + p.dS) := by
      refine mul_left_cancel₀ hD ?_
      linear_combination key2 + (p.α * exp (-(p.η * p.τ (p.k * A))) * p.k) * hSD
    refine ⟨?_, ?_, ?_⟩
    · rw [hAI]
      linear_combination (-1 : ℝ) * hSD
    · rw [hAI]
      have : p.α * exp (-(p.η * p.τ (p.k * A))) * S * (p.k * A) / p.N = (p.δ + p.dS) * A := by
        rw [div_eq_iff hN]
        linear_combination A * key3
      rw [this, sub_self]
    · rw [eq_div_iff hb] at hI
      linarith

/-! ### The endemic equilibrium function -/

-- `χ(0) = R_c κ`.
theorem chi_zero (hp : p.Admissible) : p.chi 0 = p.controlReproductionNumber * p.kappa := by
  have hb : 0 < p.μ + p.d + p.dS := by
    have := hp.dS_pos; have := hp.μ_nonneg; have := hp.d_nonneg; linarith
  have ha : 0 < p.δ + p.dS := by have := hp.dS_pos; have := hp.δ_nonneg; linarith
  have hN := hp.N_pos.ne'
  have hd := hp.dS_pos.ne'
  unfold chi controlReproductionNumber kappa
  simp only [mul_zero, zero_div, zero_add]
  field_simp
  ring

theorem continuous_τ (hp : p.Admissible) : Continuous p.τ := hp.contDiff_τ.continuous

theorem differentiable_τ (hp : p.Admissible) : Differentiable ℝ p.τ :=
  hp.contDiff_τ.differentiable (by norm_num)

-- `ν(y) = τ(k y)` has derivative `deriv ν y` everywhere.
theorem hasDerivAt_ν (hp : p.Admissible) (y : ℝ) :
    HasDerivAt (fun z => p.τ (p.k * z)) (deriv (fun z => p.τ (p.k * z)) y) y := by
  have : DifferentiableAt ℝ (fun z => p.τ (p.k * z)) y :=
    ((differentiable_τ hp) (p.k * y)).comp y ((differentiableAt_id.const_mul p.k))
  exact this.hasDerivAt

-- `χ'(y) = -π_S α (μ + d + δ₁ + d_S) e^{-η ν(y)} / (α k y / N + d_S)² · W(y)` for `y ≥ 0`.
theorem hasDerivAt_chi (hp : p.Admissible) {y : ℝ} (hy : 0 ≤ y) :
    HasDerivAt p.chi (-(p.piS * p.α * (p.μ + p.d + p.δ₁ + p.dS) * exp (-(p.η * p.τ (p.k * y))) /
      (p.α * p.k * y / p.N + p.dS) ^ 2) * p.W y) y := by
  have hD := denom_pos hp hy
  have hN := hp.N_pos.ne'
  have hν := hasDerivAt_ν hp y
  have hexp : HasDerivAt (fun z => exp (-(p.η * p.τ (p.k * z))))
      (exp (-(p.η * p.τ (p.k * y))) * (-(p.η * deriv (fun z => p.τ (p.k * z)) y))) y :=
    ((hν.const_mul p.η).neg).exp
  have hnum : HasDerivAt (fun z => p.piS * p.α * exp (-(p.η * p.τ (p.k * z))) *
      (p.μ + p.d + p.δ₁ + p.dS))
      (p.piS * p.α * (exp (-(p.η * p.τ (p.k * y))) * (-(p.η * deriv (fun z => p.τ (p.k * z)) y)))
        * (p.μ + p.d + p.δ₁ + p.dS)) y :=
    (hexp.const_mul (p.piS * p.α)).mul_const _
  have hden : HasDerivAt (fun z => p.α * p.k * z / p.N + p.dS) (p.α * p.k * 1 / p.N) y :=
    (((hasDerivAt_id y).const_mul (p.α * p.k)).div_const p.N).add_const p.dS
  refine (hnum.div hden hD.ne').congr_deriv ?_
  unfold W
  field_simp
  ring

theorem continuousOn_chi (hp : p.Admissible) : ContinuousOn p.chi (Ici 0) :=
  fun _ hy => (hasDerivAt_chi hp hy).continuousAt.continuousWithinAt

-- `χ(y) → 0` as `y → ∞`.
theorem tendsto_chi_atTop (hp : p.Admissible) : Tendsto p.chi atTop (𝓝 0) := by
  have hα := hp.α_pos; have hN := hp.N_pos; have hd := hp.dS_pos; have hk := k_pos hp
  have hc : 0 < p.μ + p.d + p.δ₁ + p.dS := by
    have := hp.μ_nonneg; have := hp.d_nonneg; have := hp.δ₁_nonneg; linarith
  set C := p.piS * p.α * (p.μ + p.d + p.δ₁ + p.dS) with hC
  have hC0 : 0 < C := by have := hp.piS_pos; positivity
  have hlin : Tendsto (fun y : ℝ => p.α * p.k * y / p.N + p.dS) atTop atTop := by
    have h1 : Tendsto (fun y : ℝ => p.α * p.k / p.N * y) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity)
    refine tendsto_atTop_add_const_right _ _ ?_
    convert h1 using 1
    ext y; ring
  have hup : Tendsto (fun y : ℝ => C / (p.α * p.k * y / p.N + p.dS)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with y hy
    have := denom_pos hp hy
    unfold chi
    have := hp.piS_pos
    positivity
  · filter_upwards [eventually_ge_atTop 0] with y hy
    have hD := denom_pos hp hy
    unfold chi
    rw [div_le_div_iff_of_pos_right hD]
    have he : exp (-(p.η * p.τ (p.k * y))) ≤ 1 := by
      rw [exp_le_one_iff, neg_nonpos]
      exact mul_nonneg hp.η_nonneg (hp.τ_nonneg _)
    rw [hC]
    have := hp.piS_pos
    calc p.piS * p.α * exp (-(p.η * p.τ (p.k * y))) * (p.μ + p.d + p.δ₁ + p.dS)
        ≤ p.piS * p.α * 1 * (p.μ + p.d + p.δ₁ + p.dS) := by gcongr
      _ = p.piS * p.α * (p.μ + p.d + p.δ₁ + p.dS) := by ring

-- If `W > 0` on `(0, ∞)`, then `χ` is strictly decreasing on `[0, ∞)`.
theorem strictAntiOn_chi (hp : p.Admissible) (hW : ∀ y, 0 < y → 0 < p.W y) :
    StrictAntiOn p.chi (Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) (continuousOn_chi hp) ?_
  intro y hy
  rw [interior_Ici] at hy
  rw [(hasDerivAt_chi hp (le_of_lt hy)).deriv]
  have hD := denom_pos hp (le_of_lt hy)
  have hc : 0 < p.μ + p.d + p.δ₁ + p.dS := by
    have := hp.μ_nonneg; have := hp.d_nonneg; have := hp.δ₁_nonneg; have := hp.dS_pos; linarith
  have := hp.piS_pos; have := hp.α_pos
  have hpos : 0 < p.piS * p.α * (p.μ + p.d + p.δ₁ + p.dS) * exp (-(p.η * p.τ (p.k * y))) /
      (p.α * p.k * y / p.N + p.dS) ^ 2 := by positivity
  nlinarith [hW y hy]

/-! ### Counting endemic equilibria (Proposition 2) -/

-- An equilibrium exists for every root `A > 0` of `χ(A) = κ`.
theorem exists_isEquilibrium_of_chi_eq (hp : p.Admissible) {A : ℝ} (hA : 0 < A)
    (h : p.chi A = p.kappa) : ∃ S I, p.IsEquilibrium S A I :=
  ⟨_, _, (isEquilibrium_iff hp hA).2 ⟨rfl, rfl, h⟩⟩

-- Some `Y > 0` has `χ(y) < κ` for all `y ≥ Y`.
theorem exists_chi_lt_kappa (hp : p.Admissible) : ∃ Y, 0 < Y ∧ ∀ y, Y ≤ y → p.chi y < p.kappa := by
  have hev := (tendsto_chi_atTop hp).eventually (gt_mem_nhds (kappa_pos hp))
  obtain ⟨Y, hY⟩ := eventually_atTop.1 hev
  exact ⟨max Y 1, by positivity, fun y hy => hY y (le_trans (le_max_left _ _) hy)⟩

-- If `R_c > 1`, there is an endemic equilibrium.
theorem exists_endemic_of_one_lt (hp : p.Admissible) (hR : 1 < p.controlReproductionNumber) :
    ∃ S A I, 0 < A ∧ p.IsEquilibrium S A I := by
  obtain ⟨Y, hY, hYκ⟩ := exists_chi_lt_kappa hp
  have hκ := kappa_pos hp
  have h0 : p.kappa < p.chi 0 := by rw [chi_zero hp]; nlinarith
  have hcont : ContinuousOn p.chi (Icc 0 Y) := (continuousOn_chi hp).mono Icc_subset_Ici_self
  obtain ⟨A, hA, hχA⟩ := intermediate_value_Icc' hY.le hcont
    ⟨(hYκ Y le_rfl).le, h0.le⟩
  have hA0 : 0 < A := by
    rcases hA.1.eq_or_lt with h | h
    · subst h; exact absurd hχA h0.ne'
    · exact h
  obtain ⟨S, I, hE⟩ := exists_isEquilibrium_of_chi_eq hp hA0 hχA
  exact ⟨S, A, I, hA0, hE⟩

-- If `W > 0` on `(0, ∞)` and `R_c ≤ 1`, there is no endemic equilibrium.
theorem not_exists_endemic_of_le_one (hp : p.Admissible) (hW : ∀ y, 0 < y → 0 < p.W y)
    (hR : p.controlReproductionNumber ≤ 1) : ¬ ∃ S A I, 0 < A ∧ p.IsEquilibrium S A I := by
  rintro ⟨S, A, I, hA, hE⟩
  have hχ := ((isEquilibrium_iff hp hA).1 hE).2.2
  have hlt := strictAntiOn_chi hp hW (le_refl (0 : ℝ)) (le_of_lt hA) hA
  rw [chi_zero hp, hχ] at hlt
  have hκ := kappa_pos hp
  nlinarith

-- If `W > 0` on `(0, ∞)` and `R_c > 1`, there is exactly one endemic equilibrium.
theorem existsUnique_endemic_of_one_lt (hp : p.Admissible) (hW : ∀ y, 0 < y → 0 < p.W y)
    (hR : 1 < p.controlReproductionNumber) :
    ∃! E : ℝ × ℝ × ℝ, 0 < E.2.1 ∧ p.IsEquilibrium E.1 E.2.1 E.2.2 := by
  obtain ⟨S, A, I, hA, hE⟩ := exists_endemic_of_one_lt hp hR
  refine ⟨(S, A, I), ⟨hA, hE⟩, ?_⟩
  rintro ⟨S', A', I'⟩ ⟨hA', hE'⟩
  have h1 := (isEquilibrium_iff hp hA).1 hE
  have h2 := (isEquilibrium_iff hp hA').1 hE'
  have hAA : A' = A := (strictAntiOn_chi hp hW).injOn (le_of_lt hA') (le_of_lt hA)
    (h2.2.2.trans h1.2.2.symm)
  simp only at h2
  rw [h2.1, h2.2.1, h1.1, h1.2.1, hAA]

-- If `R_c < 1` and `χ(A*) > κ` for some `A* > 0`, there are two endemic equilibria, one on each
-- side of `A*`.
theorem exists_two_endemic (hp : p.Admissible) (hR : p.controlReproductionNumber < 1)
    {Astar : ℝ} (hAstar : 0 < Astar) (hχ : p.kappa < p.chi Astar) :
    ∃ A₁ A₂, 0 < A₁ ∧ A₁ < Astar ∧ Astar < A₂ ∧ (∃ S I, p.IsEquilibrium S A₁ I) ∧
      ∃ S I, p.IsEquilibrium S A₂ I := by
  have hκ := kappa_pos hp
  have h0 : p.chi 0 < p.kappa := by rw [chi_zero hp]; nlinarith
  obtain ⟨Y, hY, hYκ⟩ := exists_chi_lt_kappa hp
  set Y' := max Y (Astar + 1) with hY'
  have hY'κ : p.chi Y' < p.kappa := hYκ Y' (le_max_left _ _)
  have hAY : Astar < Y' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  obtain ⟨A₁, hA₁, hχ₁⟩ := intermediate_value_Icc hAstar.le
    ((continuousOn_chi hp).mono Icc_subset_Ici_self) ⟨h0.le, hχ.le⟩
  obtain ⟨A₂, hA₂, hχ₂⟩ := intermediate_value_Icc' hAY.le
    ((continuousOn_chi hp).mono (fun y hy => le_trans hAstar.le hy.1)) ⟨hY'κ.le, hχ.le⟩
  have hA₁0 : 0 < A₁ := by
    rcases hA₁.1.eq_or_lt with h | h
    · subst h; exact absurd hχ₁ h0.ne
    · exact h
  have hA₁A : A₁ < Astar := by
    rcases hA₁.2.eq_or_lt with h | h
    · subst h; exact absurd hχ₁ hχ.ne'
    · exact h
  have hAA₂ : Astar < A₂ := by
    rcases hA₂.1.eq_or_lt with h | h
    · subst h; exact absurd hχ₂ hχ.ne'
    · exact h
  exact ⟨A₁, A₂, hA₁0, hA₁A, hAA₂, exists_isEquilibrium_of_chi_eq hp hA₁0 hχ₁,
    exists_isEquilibrium_of_chi_eq hp (hAstar.trans hAA₂) hχ₂⟩

-- If `χ(y) < κ` for every `y > 0`, there is no endemic equilibrium.
theorem not_exists_endemic_of_chi_lt (hp : p.Admissible) (h : ∀ y, 0 < y → p.chi y < p.kappa) :
    ¬ ∃ S A I, 0 < A ∧ p.IsEquilibrium S A I := by
  rintro ⟨S, A, I, hA, hE⟩
  exact (h A hA).ne ((isEquilibrium_iff hp hA).1 hE).2.2

/-! ### Near the threshold, with the transmission rate as parameter -/

-- `ν'(y) = τ'(k y) k`.
theorem deriv_ν (hp : p.Admissible) (y : ℝ) :
    deriv (fun z => p.τ (p.k * z)) y = deriv p.τ (p.k * y) * p.k := by
  have h1 : HasDerivAt (fun z => p.k * z) p.k y := by
    simpa using (hasDerivAt_id y).const_mul p.k
  have h : HasDerivAt (fun z => p.τ (p.k * z)) (deriv p.τ (p.k * y) * p.k) y :=
    ((differentiable_τ hp) (p.k * y)).hasDerivAt.comp y h1
  exact h.deriv

-- The control reproduction number is linear in the transmission rate.
theorem controlReproductionNumber_withα (a : ℝ) :
    ({ p with α := a } : Params).controlReproductionNumber * p.α =
      a * p.controlReproductionNumber := by
  unfold controlReproductionNumber
  ring

theorem Admissible.withα (hp : p.Admissible) {a : ℝ} (ha : 0 < a) :
    ({ p with α := a } : Params).Admissible :=
  ⟨hp.piS_pos, hp.dS_pos, ha, hp.N_pos, hp.δ_nonneg, hp.δ₁_nonneg, hp.μ_nonneg, hp.d_nonneg,
    hp.η_nonneg, hp.τ_nonneg, hp.contDiff_τ⟩

-- If `R_c = 1` and `W > 0` on `(0, ∞)`, then for every transmission rate `a` above `α` and
-- close enough to it there is exactly one endemic equilibrium.
theorem existsUnique_endemic_near_threshold (hp : p.Admissible)
    (hR : p.controlReproductionNumber = 1) (hW : ∀ y, 0 < y → 0 < p.W y) :
    ∃ ε > 0, ∀ a, p.α < a → a < p.α + ε →
      ∃! E : ℝ × ℝ × ℝ, 0 < E.2.1 ∧
        ({ p with α := a } : Params).IsEquilibrium E.1 E.2.1 E.2.2 := by
  have hα := hp.α_pos; have hN := hp.N_pos; have hdS := hp.dS_pos; have hk := k_pos hp
  have hpiS := hp.piS_pos
  have hc : 0 < p.μ + p.d + p.δ₁ + p.dS := by
    have := hp.μ_nonneg; have := hp.d_nonneg; have := hp.δ₁_nonneg; linarith
  have hκ := kappa_pos hp
  -- `|η ν'(y) y| < 1/2` for `0 ≤ y ≤ y₀`.
  set G : ℝ → ℝ := fun y => p.η * deriv (fun z => p.τ (p.k * z)) y * y with hGdef
  have hGc : Continuous G := by
    have hG' : G = fun y => p.η * (deriv p.τ (p.k * y) * p.k) * y := by
      funext y; simp only [hGdef, deriv_ν hp y]
    rw [hG']
    have hd : Continuous (deriv p.τ) := hp.contDiff_τ.continuous_deriv le_rfl
    fun_prop
  obtain ⟨r, hr, hrG⟩ := Metric.continuousAt_iff.1 hGc.continuousAt (1 / 2) (by norm_num)
  set y₀ := r / 2 with hy₀
  have hy₀pos : 0 < y₀ := by positivity
  have hG : ∀ y, 0 ≤ y → y ≤ y₀ → -(1 / 2) < G y := by
    intro y hy0 hy
    have hd : dist y 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hy0]; linarith
    have := hrG hd
    simp only [hGdef, mul_zero, Real.dist_eq, sub_zero] at this
    exact (abs_lt.1 this).1
  -- `χ(y₀) < κ`.
  have hM : p.chi y₀ < p.kappa := by
    have := strictAntiOn_chi hp hW (le_refl (0 : ℝ)) hy₀pos.le hy₀pos
    rwa [chi_zero hp, hR, one_mul] at this
  set ε := (p.kappa - p.chi y₀) * p.dS / (p.piS * (p.μ + p.d + p.δ₁ + p.dS)) with hε
  have hεpos : 0 < ε := by
    have : 0 < p.kappa - p.chi y₀ := by linarith
    positivity
  refine ⟨ε, hεpos, fun a ha haε => ?_⟩
  have hapos : 0 < a := hα.trans ha
  have hqa := hp.withα hapos
  -- Above `y₀`, `χ` of the new rate stays below `κ`.
  have hfar : ∀ y, y₀ ≤ y → ({ p with α := a } : Params).chi y < p.kappa := by
    intro y hy
    have hy0 : 0 ≤ y := hy₀pos.le.trans hy
    have hχy : p.chi y ≤ p.chi y₀ := (strictAntiOn_chi hp hW).antitoneOn hy₀pos.le hy0 hy
    set E := exp (-(p.η * p.τ (p.k * y))) with hE
    have hE0 : 0 < E := exp_pos _
    have hE1 : E ≤ 1 := by
      rw [hE, exp_le_one_iff, neg_nonpos]
      exact mul_nonneg hp.η_nonneg (hp.τ_nonneg _)
    set D₁ := a * p.k * y / p.N + p.dS with hD₁
    set D₂ := p.α * p.k * y / p.N + p.dS with hD₂
    have hD₁le : p.dS ≤ D₁ := by
      have : 0 ≤ a * p.k * y / p.N := by positivity
      linarith
    have hD₂le : p.dS ≤ D₂ := by
      have : 0 ≤ p.α * p.k * y / p.N := by positivity
      linarith
    have hD₁0 : 0 < D₁ := hdS.trans_le hD₁le
    have hD₂0 : 0 < D₂ := hdS.trans_le hD₂le
    set c := p.μ + p.d + p.δ₁ + p.dS with hcdef
    have hqχ : ({ p with α := a } : Params).chi y = p.piS * a * E * c / D₁ := rfl
    have hpχ : p.chi y = p.piS * p.α * E * c / D₂ := rfl
    have hdiff : p.piS * a * E * c / D₁ - p.piS * p.α * E * c / D₂ =
        p.piS * E * c * p.dS * (a - p.α) / (D₁ * D₂) := by
      rw [div_sub_div _ _ hD₁0.ne' hD₂0.ne']
      congr 1
      rw [hD₁, hD₂]
      ring
    have hbound : p.piS * E * c * p.dS * (a - p.α) / (D₁ * D₂) ≤
        p.piS * c * (a - p.α) / p.dS := by
      rw [div_le_div_iff₀ (by positivity) hdS]
      have hDD : p.dS * p.dS ≤ D₁ * D₂ := mul_le_mul hD₁le hD₂le hdS.le hD₁0.le
      have hEDD : E * (p.dS * p.dS) ≤ 1 * (D₁ * D₂) :=
        mul_le_mul hE1 hDD (by positivity) zero_le_one
      have hpos : 0 ≤ p.piS * c * (a - p.α) := by
        have : 0 ≤ a - p.α := by linarith
        positivity
      calc p.piS * E * c * p.dS * (a - p.α) * p.dS
          = (p.piS * c * (a - p.α)) * (E * (p.dS * p.dS)) := by ring
        _ ≤ (p.piS * c * (a - p.α)) * (1 * (D₁ * D₂)) := mul_le_mul_of_nonneg_left hEDD hpos
        _ = p.piS * c * (a - p.α) * (D₁ * D₂) := by ring
    have hsmall : p.piS * c * (a - p.α) / p.dS < p.kappa - p.chi y₀ := by
      rw [div_lt_iff₀ hdS]
      have h1 : a - p.α < ε := by linarith
      have h2 : p.piS * c * (a - p.α) < p.piS * c * ε := by
        have : 0 < p.piS * c := by positivity
        exact mul_lt_mul_of_pos_left h1 this
      have h3 : p.piS * c * ε = (p.kappa - p.chi y₀) * p.dS := by
        rw [hε]; field_simp
      linarith
    rw [hqχ]
    rw [hpχ] at hχy
    linarith
  -- Below `y₀`, `χ` of the new rate is strictly decreasing.
  have hnear : StrictAntiOn ({ p with α := a } : Params).chi (Icc 0 y₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 y₀)
      ((continuousOn_chi hqa).mono Icc_subset_Ici_self) ?_
    intro y hy
    rw [interior_Icc] at hy
    rw [(hasDerivAt_chi hqa hy.1.le).deriv]
    have hWq : 0 < ({ p with α := a } : Params).W y := by
      have hWp := hW y hy.1
      have hGy := hG y hy.1.le hy.2.le
      have hq : ({ p with α := a } : Params).W y =
          p.W y + (a - p.α) * (p.k / p.N) * (G y + 1) := by
        change p.η * deriv (fun z => p.τ (p.k * z)) y * (a * p.k * y / p.N + p.dS) +
            a * p.k / p.N = _
        rw [hGdef]
        unfold W
        ring
      rw [hq]
      have : 0 < (a - p.α) * (p.k / p.N) * (G y + 1) := by
        have h1 : 0 < a - p.α := by linarith
        have h2 : 0 < G y + 1 := by linarith
        exact mul_pos (mul_pos h1 (div_pos hk hN)) h2
      linarith
    have hD := denom_pos hqa hy.1.le
    have hpos : 0 < ({ p with α := a } : Params).piS * ({ p with α := a } : Params).α *
        (({ p with α := a } : Params).μ + ({ p with α := a } : Params).d +
          ({ p with α := a } : Params).δ₁ + ({ p with α := a } : Params).dS) *
        exp (-(({ p with α := a } : Params).η *
          ({ p with α := a } : Params).τ (({ p with α := a } : Params).k * y))) /
        (({ p with α := a } : Params).α * ({ p with α := a } : Params).k * y /
          ({ p with α := a } : Params).N + ({ p with α := a } : Params).dS) ^ 2 := by
      change 0 < p.piS * a * (p.μ + p.d + p.δ₁ + p.dS) * exp (-(p.η * p.τ (p.k * y))) /
        (a * p.k * y / p.N + p.dS) ^ 2
      exact div_pos (mul_pos (mul_pos (mul_pos hpiS hapos) hc) (exp_pos _)) (pow_pos hD 2)
    nlinarith
  -- Existence and uniqueness.
  have hRq : 1 < ({ p with α := a } : Params).controlReproductionNumber := by
    have h := controlReproductionNumber_withα (p := p) a
    rw [hR, mul_one] at h
    refine lt_of_not_ge fun hle => ?_
    have : ({ p with α := a } : Params).controlReproductionNumber * p.α ≤ 1 * p.α :=
      mul_le_mul_of_nonneg_right hle hα.le
    linarith
  obtain ⟨S, A, I, hA, hE⟩ := exists_endemic_of_one_lt hqa hRq
  refine ⟨(S, A, I), ⟨hA, hE⟩, ?_⟩
  rintro ⟨S', A', I'⟩ ⟨hA', hE'⟩
  have h1 := (isEquilibrium_iff hqa hA).1 hE
  have h2 := (isEquilibrium_iff hqa hA').1 hE'
  have hAy : A < y₀ := lt_of_not_ge fun hle => (hfar A hle).ne h1.2.2
  have hA'y : A' < y₀ := lt_of_not_ge fun hle => (hfar A' hle).ne h2.2.2
  have hAA : A' = A := hnear.injOn ⟨hA'.le, hA'y.le⟩ ⟨hA.le, hAy.le⟩ (h2.2.2.trans h1.2.2.symm)
  simp only at h2
  rw [h2.1, h2.2.1, h1.1, h1.2.1, hAA]

end Params

end Domains.Biology.Epidemiology.ThresholdDelayEpidemic
