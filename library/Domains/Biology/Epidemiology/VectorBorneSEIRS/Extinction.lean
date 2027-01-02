/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.VectorBorneSEIRS.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Filter.IsBounded
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.IntermediateValue

/-!
# Extinction in the vector-borne SEIRS model with random delays

The decay rate of the infectious hosts in the vector-borne SEIRS model with random delays, and the
extinction of the disease when the expected survival probability of the parasite over its life
cycle is below the inverse of the constant-delay basic reproduction number.

## Main results

* For an incidence function $G$ and a positive solution,
  $\limsup_{t \to \infty} \frac1t \log I(t) \le \lambda^\ast$, where $\lambda^\ast$ is the unique
  real root of
  $\lambda + \mu + d + \alpha = \beta \int\int e^{-(\mu_v + \lambda)s - (\mu + \lambda)u}
  f_{T_1}(s) f_{T_2}(u)\, ds\, du$.
* If $R_0^\ast < 1$, or $R_0^\ast \ge 1$ and $\mathbb E(e^{-(\mu_v T_1 + \mu T_2)}) < 1/R_0^\ast$,
  then for an incidence function $G$ and a positive solution
  $\limsup_{t \to \infty} \frac1t \log I(t) < -\lambda$ for some $\lambda > 0$, and $I(t) \to 0$.
-/

public section

open MeasureTheory Set Filter Real
open scoped Topology

namespace Domains.Biology.Epidemiology.VectorBorneSEIRS

namespace Parameters

variable (p : Parameters) (G : ℝ → ℝ)

/-! ### The characteristic function -/

-- The Laplace transform `∫_{t₀}^{h₁} f₁(s) e^{-x s} ds` of the density of `T₁`.
@[nolint docBlame]
noncomputable def laplace₁ (x : ℝ) : ℝ :=
  ∫ s in p.t₀..p.h₁, p.f₁ s * exp (-(x * s))

-- The Laplace transform `∫_{t₀}^{h₂} f₂(u) e^{-x u} du` of the density of `T₂`.
@[nolint docBlame]
noncomputable def laplace₂ (x : ℝ) : ℝ :=
  ∫ u in p.t₀..p.h₂, p.f₂ u * exp (-(x * u))

-- The characteristic function `β L₁(μ_v + λ) L₂(μ + λ) - (μ + d + α) - λ`.
@[nolint docBlame]
noncomputable def charFun (lam : ℝ) : ℝ :=
  p.β * (p.laplace₁ (p.μv + lam) * p.laplace₂ (p.μ + lam)) - (p.μ + p.d + p.α) - lam

theorem laplace₁_def (x : ℝ) : p.laplace₁ x = ∫ s in p.t₀..p.h₁, p.f₁ s * exp (-(x * s)) := by
  rw [laplace₁]

theorem laplace₂_def (x : ℝ) : p.laplace₂ x = ∫ u in p.t₀..p.h₂, p.f₂ u * exp (-(x * u)) := by
  rw [laplace₂]

theorem charFun_def (lam : ℝ) : p.charFun lam =
    p.β * (p.laplace₁ (p.μv + lam) * p.laplace₂ (p.μ + lam)) - (p.μ + p.d + p.α) - lam := by
  rw [charFun]

theorem intervalIntegrable_laplace₁ (x : ℝ) :
    IntervalIntegrable (fun s => p.f₁ s * exp (-(x * s))) volume p.t₀ p.h₁ :=
  p.f₁_integrable.mul_continuousOn (by fun_prop)

theorem intervalIntegrable_laplace₂ (x : ℝ) :
    IntervalIntegrable (fun u => p.f₂ u * exp (-(x * u))) volume p.t₀ p.h₂ :=
  p.f₂_integrable.mul_continuousOn (by fun_prop)

theorem laplace₁_nonneg (x : ℝ) : 0 ≤ p.laplace₁ x := by
  rw [laplace₁_def]
  exact intervalIntegral.integral_nonneg p.t₀_le_h₁
    fun s hs => mul_nonneg (p.f₁_nonneg s hs) (exp_pos _).le

theorem laplace₂_nonneg (x : ℝ) : 0 ≤ p.laplace₂ x := by
  rw [laplace₂_def]
  exact intervalIntegral.integral_nonneg p.t₀_le_h₂
    fun u hu => mul_nonneg (p.f₂_nonneg u hu) (exp_pos _).le

theorem laplace₁_zero : p.laplace₁ 0 = 1 := by
  simp [laplace₁_def, p.f₁_integral]

theorem laplace₂_zero : p.laplace₂ 0 = 1 := by
  simp [laplace₂_def, p.f₂_integral]

theorem laplace₁_antitone : Antitone p.laplace₁ := by
  intro x y hxy
  rw [laplace₁_def, laplace₁_def]
  refine intervalIntegral.integral_mono_on p.t₀_le_h₁ (p.intervalIntegrable_laplace₁ y)
    (p.intervalIntegrable_laplace₁ x) fun s hs => ?_
  have hs0 : 0 ≤ s := p.t₀_nonneg.trans hs.1
  exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith)) (p.f₁_nonneg s hs)

theorem laplace₂_antitone : Antitone p.laplace₂ := by
  intro x y hxy
  rw [laplace₂_def, laplace₂_def]
  refine intervalIntegral.integral_mono_on p.t₀_le_h₂ (p.intervalIntegrable_laplace₂ y)
    (p.intervalIntegrable_laplace₂ x) fun u hu => ?_
  have hu0 : 0 ≤ u := p.t₀_nonneg.trans hu.1
  exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith)) (p.f₂_nonneg u hu)

-- The Laplace transform of a density supported in `[t₀, h]` is continuous.
private theorem continuous_laplace_aux {f : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) :
    Continuous fun x => ∫ s in a..b, f s * exp (-(x * s)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  refine intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun s => |f s| * exp ((|x₀| + 1) * b)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun x =>
      (hf.mul_continuousOn (by fun_prop : ContinuousOn (fun s => exp (-(x * s))) _)).def'.1
  · filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
    refine Eventually.of_forall fun s hs => ?_
    rw [uIoc_of_le hab] at hs
    have hs0 : 0 ≤ s := ha.trans hs.1.le
    have hx' : |x| ≤ |x₀| + 1 := by
      have := abs_sub_abs_le_abs_sub x x₀
      rw [Metric.mem_ball, Real.dist_eq] at hx
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (abs_nonneg _)
    have h1 : -(x * s) ≤ |x| * s := by
      have := neg_abs_le x
      nlinarith
    have h2 : |x| * s ≤ (|x₀| + 1) * b := by
      have := abs_nonneg x
      exact mul_le_mul hx' hs.2 hs0 (by positivity)
    linarith
  · exact hf.abs.mul_const _
  · exact Eventually.of_forall fun s _ =>
      (by fun_prop : Continuous fun x => f s * exp (-(x * s))).continuousAt

theorem continuous_laplace₁ : Continuous p.laplace₁ := by
  simp_rw [funext p.laplace₁_def]
  exact continuous_laplace_aux p.t₀_nonneg p.t₀_le_h₁ p.f₁_integrable

theorem continuous_laplace₂ : Continuous p.laplace₂ := by
  simp_rw [funext p.laplace₂_def]
  exact continuous_laplace_aux p.t₀_nonneg p.t₀_le_h₂ p.f₂_integrable

-- The double integral of the characteristic equation factors into the two Laplace transforms.
theorem kernel_eq (lam : ℝ) :
    (∫ u in p.t₀..p.h₂, ∫ s in p.t₀..p.h₁,
      exp (-(p.μv + lam) * s - (p.μ + lam) * u) * p.f₁ s * p.f₂ u) =
      p.laplace₁ (p.μv + lam) * p.laplace₂ (p.μ + lam) := by
  have h1 : ∀ u, (∫ s in p.t₀..p.h₁, exp (-(p.μv + lam) * s - (p.μ + lam) * u) * p.f₁ s * p.f₂ u) =
      p.laplace₁ (p.μv + lam) * (p.f₂ u * exp (-((p.μ + lam) * u))) := by
    intro u
    have : (fun s => exp (-(p.μv + lam) * s - (p.μ + lam) * u) * p.f₁ s * p.f₂ u) =
        fun s => (p.f₁ s * exp (-((p.μv + lam) * s))) * (p.f₂ u * exp (-((p.μ + lam) * u))) := by
      funext s
      rw [show -(p.μv + lam) * s - (p.μ + lam) * u = -((p.μv + lam) * s) + -((p.μ + lam) * u) by
        ring, exp_add]
      ring
    rw [this, intervalIntegral.integral_mul_const, laplace₁_def]
  simp_rw [h1]
  rw [intervalIntegral.integral_const_mul, laplace₂_def]

theorem charFun_strictAnti : StrictAnti p.charFun := by
  intro x y hxy
  rw [charFun_def, charFun_def]
  have h1 := p.laplace₁_antitone (by linarith : p.μv + x ≤ p.μv + y)
  have h2 := p.laplace₂_antitone (by linarith : p.μ + x ≤ p.μ + y)
  have h3 := p.laplace₁_nonneg (p.μv + y)
  have h4 := p.laplace₂_nonneg (p.μ + y)
  have h5 : p.laplace₁ (p.μv + y) * p.laplace₂ (p.μ + y) ≤
      p.laplace₁ (p.μv + x) * p.laplace₂ (p.μ + x) :=
    mul_le_mul h1 h2 h4 (h3.trans h1)
  nlinarith [p.β_pos]

theorem continuous_charFun : Continuous p.charFun := by
  simp_rw [funext p.charFun_def]
  have h1 := p.continuous_laplace₁
  have h2 := p.continuous_laplace₂
  fun_prop

theorem existsUnique_charFun_eq_zero : ∃! lam, p.charFun lam = 0 := by
  have hμ := p.μ_pos
  have hd := p.d_nonneg
  have hα := p.α_nonneg
  have hβ := p.β_pos
  set c := p.μ + p.d + p.α
  have hlo : 0 ≤ p.charFun (-c) := by
    rw [charFun_def]
    have := mul_nonneg (p.laplace₁_nonneg (p.μv + -c)) (p.laplace₂_nonneg (p.μ + -c))
    nlinarith
  have hhi : p.charFun p.β ≤ 0 := by
    rw [charFun_def]
    have h1 : p.laplace₁ (p.μv + p.β) ≤ 1 :=
      p.laplace₁_zero ▸ p.laplace₁_antitone (by linarith [p.μv_nonneg])
    have h2 : p.laplace₂ (p.μ + p.β) ≤ 1 :=
      p.laplace₂_zero ▸ p.laplace₂_antitone (by linarith)
    have h3 := p.laplace₁_nonneg (p.μv + p.β)
    have h4 := p.laplace₂_nonneg (p.μ + p.β)
    have : p.laplace₁ (p.μv + p.β) * p.laplace₂ (p.μ + p.β) ≤ 1 := by nlinarith
    nlinarith
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc' (by linarith : -c ≤ p.β)
    p.continuous_charFun.continuousOn ⟨hhi, hlo⟩
  exact ⟨x, hx, fun y hy => p.charFun_strictAnti.injective (hy.trans hx.symm)⟩

/-- **Decay rate of the infectious hosts.** For an effective contact rate $\beta > 0$, a natural
death rate $\mu > 0$, a disease death rate $d \ge 0$, a recovery rate $\alpha \ge 0$, a vector death
rate $\mu_v \ge 0$, a time $t_0 \ge 0$, bounds $h_1, h_2 \ge t_0$ and probability densities
$f_{T_1}$ on $[t_0, h_1]$ and $f_{T_2}$ on $[t_0, h_2]$ of the incubation periods $T_1$ in the
vector and $T_2$ in the host, the decay rate $\lambda^\ast$ is the unique real root of

$$\lambda + \mu + d + \alpha = \beta \int_{t_0}^{h_2} \int_{t_0}^{h_1}
e^{-(\mu_v + \lambda) s - (\mu + \lambda) u} f_{T_1}(s) f_{T_2}(u)\, ds\, du.$$

This root is introduced here, as the rate in the exponential decay estimate in place of the bound
$\beta \frac{B}{\mu} \mathbb E\big(e^{-(\mu_v T_1 + \mu T_2)}\big) - (\mu + d + \alpha)$ of the
page, with $B$ the host birth rate.

Source: the exponential decay estimate on the repository page
[Extinction in a vector-borne SEIRS model with random delays](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/vector-borne-disease-models/vector-borne-seirs-model-with-random-delays/extinction-and-permanence-in-a-vector-borne-seirs-model-with-random-delays.md),
which credits [Divine Wanduku and B. O. Oluyede, *Some asymptotic properties of SEIRS models with
nonlinear incidence and random delays* (Lemma 4.1 and Theorem 4.1)][wanduku2020some] (not read;
unverified). -/
noncomputable def decayRate : ℝ :=
  Classical.choose p.existsUnique_charFun_eq_zero.exists

theorem decayRate_def : p.decayRate = Classical.choose p.existsUnique_charFun_eq_zero.exists := by
  rw [decayRate]

theorem charFun_decayRate : p.charFun p.decayRate = 0 := by
  rw [decayRate_def]
  exact Classical.choose_spec p.existsUnique_charFun_eq_zero.exists

theorem decayRate_eq_iff (lam : ℝ) : p.decayRate = lam ↔ p.charFun lam = 0 := by
  constructor
  · rintro rfl
    exact p.charFun_decayRate
  · intro h
    exact p.charFun_strictAnti.injective (p.charFun_decayRate.trans h.symm)

theorem decayRate_add_eq : p.decayRate + p.μ + p.d + p.α = p.β * ∫ u in p.t₀..p.h₂,
    ∫ s in p.t₀..p.h₁, exp (-(p.μv + p.decayRate) * s - (p.μ + p.decayRate) * u) *
      p.f₁ s * p.f₂ u := by
  have := p.charFun_decayRate
  rw [charFun_def] at this
  rw [p.kernel_eq]
  linarith

theorem charFun_neg_of_decayRate_lt {lam : ℝ} (h : p.decayRate < lam) : p.charFun lam < 0 :=
  p.charFun_decayRate ▸ p.charFun_strictAnti h


theorem expectedSurvival_eq : p.expectedSurvival = p.laplace₁ p.μv * p.laplace₂ p.μ := by
  have := p.kernel_eq 0
  simp only [add_zero] at this
  rw [expectedSurvival_def, ← this]
  congr 1
  funext u
  congr 1
  funext s
  ring_nf

-- The Laplace transform of `f₁` at `x ≥ 0` is at least `e^{-x h₁}`.
private theorem exp_le_laplace₁ {x : ℝ} (hx : 0 ≤ x) : exp (-(x * p.h₁)) ≤ p.laplace₁ x := by
  rw [laplace₁_def]
  calc exp (-(x * p.h₁)) = ∫ s in p.t₀..p.h₁, p.f₁ s * exp (-(x * p.h₁)) := by
        rw [intervalIntegral.integral_mul_const, p.f₁_integral, one_mul]
    _ ≤ _ := intervalIntegral.integral_mono_on p.t₀_le_h₁ (p.f₁_integrable.mul_const _)
        (p.intervalIntegrable_laplace₁ x) fun s hs =>
          mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith [hs.2])) (p.f₁_nonneg s hs)

-- The Laplace transform of `f₂` at `x ≥ 0` is at least `e^{-x h₂}`.
private theorem exp_le_laplace₂ {x : ℝ} (hx : 0 ≤ x) : exp (-(x * p.h₂)) ≤ p.laplace₂ x := by
  rw [laplace₂_def]
  calc exp (-(x * p.h₂)) = ∫ u in p.t₀..p.h₂, p.f₂ u * exp (-(x * p.h₂)) := by
        rw [intervalIntegral.integral_mul_const, p.f₂_integral, one_mul]
    _ ≤ _ := intervalIntegral.integral_mono_on p.t₀_le_h₂ (p.f₂_integrable.mul_const _)
        (p.intervalIntegrable_laplace₂ x) fun u hu =>
          mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith [hu.2])) (p.f₂_nonneg u hu)

/-- **Range of the expected survival probability rate.** For a vector death rate $\mu_v \ge 0$, a
natural death rate $\mu > 0$, a time $t_0 \ge 0$, bounds $h_1, h_2 \ge t_0$ and incubation periods
$T_1$ in the vector and $T_2$ in the host with probability densities on $[t_0, h_1]$ and
$[t_0, h_2]$, the expected survival probability rate of the parasite satisfies
$0 < \mathbb E\big(e^{-(\mu_v T_1 + \mu T_2)}\big) \le 1$.

Source: as stated on the repository page
[Extinction in a vector-borne SEIRS model with random delays](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/vector-borne-disease-models/vector-borne-seirs-model-with-random-delays/extinction-and-permanence-in-a-vector-borne-seirs-model-with-random-delays.md),
which credits [Divine Wanduku and B. O. Oluyede, *Some asymptotic properties of SEIRS models with
nonlinear incidence and random delays* (Section 2 and Theorem 4.1)][wanduku2020some] (not read;
unverified). -/
theorem expectedSurvival_mem_Ioc : p.expectedSurvival ∈ Ioc 0 1 := by
  rw [expectedSurvival_eq]
  have h1 : p.laplace₁ p.μv ≤ 1 := p.laplace₁_zero ▸ p.laplace₁_antitone p.μv_nonneg
  have h2 : p.laplace₂ p.μ ≤ 1 := p.laplace₂_zero ▸ p.laplace₂_antitone p.μ_pos.le
  have h3 := (exp_pos _).trans_le (p.exp_le_laplace₁ p.μv_nonneg)
  have h4 := (exp_pos _).trans_le (p.exp_le_laplace₂ p.μ_pos.le)
  exact ⟨mul_pos h3 h4, by nlinarith⟩

theorem charFun_zero : p.charFun 0 = p.β * p.expectedSurvival - (p.μ + p.d + p.α) := by
  rw [charFun_def, expectedSurvival_eq]
  simp

/-! ### The decay estimate -/

-- The delayed incidence of a positive solution is nonnegative.
theorem delayedIncidence_nonneg (hG : IsIncidence G) {S I : ℝ → ℝ}
    (hS : ∀ t, 0 < S t) (hI : ∀ t, 0 < I t) (t : ℝ) : 0 ≤ p.delayedIncidence G S I t := by
  rw [delayedIncidence_def]
  refine intervalIntegral.integral_nonneg p.t₀_le_h₂ fun u hu => ?_
  refine intervalIntegral.integral_nonneg p.t₀_le_h₁ fun s hs => ?_
  have h1 := p.f₂_nonneg u hu
  have h2 := p.f₁_nonneg s hs
  have h3 := (hS (t - u)).le
  have h4 := hG.nonneg (hI (t - s - u)).le
  positivity

-- If `S(t - u) ≤ S̄` for the delays `u` and `I(τ) ≤ M e^{λ τ}` on the delay window, the delayed
-- incidence is at most `S̄ M e^{λ t} L₁(μ_v + λ) L₂(μ + λ)`.
theorem delayedIncidence_le (hG : IsIncidence G) {S I : ℝ → ℝ}
    (hS : ∀ t, 0 < S t) (hI : ∀ t, 0 < I t) {t Sbar M lam : ℝ} (hM : 0 ≤ M) (hSbar : 0 ≤ Sbar)
    (hSle : ∀ u ∈ Icc p.t₀ p.h₂, S (t - u) ≤ Sbar)
    (hIle : ∀ τ ∈ Icc (t - (p.h₁ + p.h₂)) t, I τ ≤ M * exp (lam * τ)) :
    p.delayedIncidence G S I t ≤
      Sbar * M * exp (lam * t) * (p.laplace₁ (p.μv + lam) * p.laplace₂ (p.μ + lam)) := by
  have hL₁ := p.laplace₁_nonneg (p.μv + lam)
  have hL₂ := p.laplace₂_nonneg (p.μ + lam)
  set C := Sbar * M * exp (lam * t) * p.laplace₁ (p.μv + lam) with hC
  have hC0 : 0 ≤ C := by positivity
  have hinner : ∀ u ∈ Icc p.t₀ p.h₂, (∫ s in p.t₀..p.h₁, p.f₂ u * p.f₁ s *
      exp (-(p.μv * s) - p.μ * u) * S (t - u) * G (I (t - s - u))) ≤
      p.f₂ u * exp (-((p.μ + lam) * u)) * C := by
    intro u hu
    have hfu := p.f₂_nonneg u hu
    have hu0 : 0 ≤ u := p.t₀_nonneg.trans hu.1
    have hK : p.f₂ u * exp (-((p.μ + lam) * u)) * C = ∫ s in p.t₀..p.h₁,
        p.f₁ s * exp (-((p.μv + lam) * s)) *
          (p.f₂ u * exp (-((p.μ + lam) * u)) * Sbar * M * exp (lam * t)) := by
      rw [intervalIntegral.integral_mul_const, ← laplace₁_def, hC]
      ring
    rw [hK]
    -- an integrand that is not integrable has integral `0`
    by_cases hint : IntervalIntegrable (fun s => p.f₂ u * p.f₁ s * exp (-(p.μv * s) - p.μ * u) *
        S (t - u) * G (I (t - s - u))) volume p.t₀ p.h₁
    swap
    · rw [intervalIntegral.integral_undef hint, ← hK]
      positivity
    refine intervalIntegral.integral_mono_on p.t₀_le_h₁ hint
      ((p.intervalIntegrable_laplace₁ _).mul_const _) fun s hs => ?_
    have hfs := p.f₁_nonneg s hs
    have hs0 : 0 ≤ s := p.t₀_nonneg.trans hs.1
    have hτ : t - s - u ∈ Icc (t - (p.h₁ + p.h₂)) t :=
      ⟨by linarith [hs.2, hu.2], by linarith⟩
    have hGle : G (I (t - s - u)) ≤ M * exp (lam * (t - s - u)) :=
      (hG.le_self _ (hI _).le).trans (hIle _ hτ)
    have hG0 := hG.nonneg (hI (t - s - u)).le
    have hSle' := hSle u hu
    have hS0 := (hS (t - u)).le
    have hexp : exp (-(p.μv * s) - p.μ * u) * exp (lam * (t - s - u)) =
        exp (-((p.μv + lam) * s)) * exp (-((p.μ + lam) * u)) * exp (lam * t) := by
      rw [← exp_add, ← exp_add, ← exp_add]
      ring_nf
    have h0 : 0 ≤ p.f₂ u * p.f₁ s * exp (-(p.μv * s) - p.μ * u) := by positivity
    calc p.f₂ u * p.f₁ s * exp (-(p.μv * s) - p.μ * u) * S (t - u) * G (I (t - s - u))
        ≤ p.f₂ u * p.f₁ s * exp (-(p.μv * s) - p.μ * u) * Sbar *
            (M * exp (lam * (t - s - u))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hSle' h0) hGle hG0 (by positivity)
      _ = p.f₂ u * p.f₁ s * Sbar * M *
            (exp (-(p.μv * s) - p.μ * u) * exp (lam * (t - s - u))) := by ring
      _ = p.f₁ s * exp (-((p.μv + lam) * s)) *
            (p.f₂ u * exp (-((p.μ + lam) * u)) * Sbar * M * exp (lam * t)) := by
          rw [hexp]
          ring
  rw [delayedIncidence_def]
  have hout : Sbar * M * exp (lam * t) * (p.laplace₁ (p.μv + lam) * p.laplace₂ (p.μ + lam)) =
      ∫ u in p.t₀..p.h₂, p.f₂ u * exp (-((p.μ + lam) * u)) * C := by
    rw [intervalIntegral.integral_mul_const, ← laplace₂_def, hC]
    ring
  rw [hout]
  by_cases hint : IntervalIntegrable (fun u => ∫ s in p.t₀..p.h₁, p.f₂ u * p.f₁ s *
      exp (-(p.μv * s) - p.μ * u) * S (t - u) * G (I (t - s - u))) volume p.t₀ p.h₂
  · exact intervalIntegral.integral_mono_on p.t₀_le_h₂ hint
      ((p.intervalIntegrable_laplace₂ _).mul_const _) hinner
  · rw [intervalIntegral.integral_undef hint, ← hout]
    positivity

-- The infectious hosts of a positive solution decay at most at the rate `μ + d + α`.
theorem infected_ge (hG : IsIncidence G) {S E I R : ℝ → ℝ}
    (h : p.IsPositiveSolution G S E I R) {t : ℝ} (ht : p.t₀ ≤ t) :
    I p.t₀ * exp (-(p.μ + p.d + p.α) * (t - p.t₀)) ≤ I t := by
  obtain ⟨hsol, hSI, -⟩ := (p.isPositiveSolution_def G S E I R).1 h
  have hβ := p.β_pos
  have key := le_gronwallBound_of_liminf_deriv_right_le (f := fun τ => -I τ)
    (f' := fun τ => -(p.β * p.delayedIncidence G S I τ - (p.μ + p.d + p.α) * I τ))
    (δ := -I p.t₀) (K := -(p.μ + p.d + p.α)) (ε := 0) (a := p.t₀) (b := t)
    hsol.continuous_I.neg.continuousOn
    (fun x hx _r hr => (hsol.hasDerivWithinAt_I x hx.1).neg.liminf_right_slope_le hr) le_rfl
    (fun x _ => by
      have := p.delayedIncidence_nonneg G hG (fun τ => (hSI τ).1) (fun τ => (hSI τ).2) x
      nlinarith) t ⟨ht, le_rfl⟩
  have hc : -(p.μ + p.d + p.α) ≠ 0 := by
    have := p.μ_pos
    have := p.d_nonneg
    have := p.α_nonneg
    linarith
  rw [gronwallBound_of_K_ne_0 hc] at key
  simp only [zero_div, zero_mul, add_zero] at key
  linarith

-- Barrier: if `S ≤ S̄` from `T - h₂` on and `β S̄ L₁(μ_v + λ) L₂(μ + λ) < μ + d + α + λ`, then
-- `I(t) ≤ M e^{λ t}` from `T` on. It is proved here: main's
-- `MathlibExt.Analysis.ODE.DistributedDelayLinear` treats a single kernel on `[0, h]` and gives
-- only eventual smallness, and
-- `MathlibExt.Analysis.ODE.LyapunovStability.le_exp_mul_of_hasDerivWithinAt_Ici` needs
-- derivatives within `[0, ∞)` rather than right derivatives.
private theorem exists_infected_le_exp (hG : IsIncidence G) {S E I R : ℝ → ℝ}
    (h : p.IsPositiveSolution G S E I R) {T Sbar lam : ℝ} (hT : p.t₀ ≤ T)
    (hS : ∀ t, T - p.h₂ ≤ t → S t ≤ Sbar)
    (hlam : p.β * Sbar * (p.laplace₁ (p.μv + lam) * p.laplace₂ (p.μ + lam)) -
      (p.μ + p.d + p.α) - lam < 0) :
    ∃ M, 0 < M ∧ ∀ t, T ≤ t → I t ≤ M * exp (lam * t) := by
  obtain ⟨hsol, hSI, -⟩ := (p.isPositiveSolution_def G S E I R).1 h
  have hSpos : ∀ t, 0 < S t := fun t => (hSI t).1
  have hIpos : ∀ t, 0 < I t := fun t => (hSI t).2
  have hh₂ : 0 ≤ p.h₂ := p.t₀_nonneg.trans p.t₀_le_h₂
  have hH0 : 0 ≤ p.h₁ + p.h₂ := by linarith [p.t₀_nonneg.trans p.t₀_le_h₁]
  have hSbar : 0 ≤ Sbar := (hSpos T).le.trans (hS T (by linarith))
  have hg : Continuous fun τ => I τ * exp (-(lam * τ)) := hsol.continuous_I.mul (by fun_prop)
  obtain ⟨τm, -, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.2 (by linarith : T - (p.h₁ + p.h₂) ≤ T)) hg.continuousOn
  set M := I τm * exp (-(lam * τm)) + 1 with hM
  have hM0 : 0 < M := by
    have := hIpos τm
    positivity
  have hwin : ∀ τ ∈ Icc (T - (p.h₁ + p.h₂)) T, I τ < M * exp (lam * τ) := by
    intro τ hτ
    have h1 : I τ * exp (-(lam * τ)) ≤ I τm * exp (-(lam * τm)) := hmax hτ
    have h2 : I τ = I τ * exp (-(lam * τ)) * exp (lam * τ) := by
      rw [mul_assoc, ← exp_add]
      simp
    have he := exp_pos (lam * τ)
    rw [h2]
    nlinarith
  refine ⟨M, hM0, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨t₁, ht₁, hlt⟩ := hcon
  set D : ℝ → ℝ := fun t => I t - M * exp (lam * t) with hD
  have hDcont : Continuous D := hsol.continuous_I.sub (by fun_prop)
  set A := {t | T ≤ t ∧ 0 < D t} with hA_def
  have hA : A.Nonempty := ⟨t₁, ht₁, by simp only [hD]; linarith⟩
  have hAbdd : BddBelow A := ⟨T, fun t ht => ht.1⟩
  set ts := sInf A with hts
  have hTts : T ≤ ts := le_csInf hA fun t ht => ht.1
  have hbefore : ∀ τ, T ≤ τ → τ < ts → D τ ≤ 0 := by
    intro τ hτ hτts
    by_contra hpos
    push Not at hpos
    exact absurd (csInf_le hAbdd ⟨hτ, hpos⟩) (not_le.2 hτts)
  have hge : 0 ≤ D ts := by
    have hmem : ts ∈ closure A := csInf_mem_closure hA hAbdd
    have hclosed : IsClosed {t | 0 ≤ D t} := isClosed_le continuous_const hDcont
    have hsub : A ⊆ {t | 0 ≤ D t} := fun t ht => le_of_lt ht.2
    exact closure_minimal hsub hclosed hmem
  have hle : D ts ≤ 0 := by
    rcases eq_or_lt_of_le hTts with heq | hlt1
    · rw [← heq]
      have := hwin T ⟨by linarith, le_rfl⟩
      simp only [hD]
      linarith
    · have hev : ∀ᶠ τ in 𝓝[<] ts, D τ ≤ 0 := by
        filter_upwards [Ioo_mem_nhdsLT hlt1] with τ hτ using hbefore τ hτ.1.le hτ.2
      exact le_of_tendsto (hDcont.continuousWithinAt.tendsto) hev
  have hzero : D ts = 0 := le_antisymm hle hge
  have hIts : I ts = M * exp (lam * ts) := by
    simp only [hD] at hzero
    linarith
  have hhist : ∀ τ ∈ Icc (ts - (p.h₁ + p.h₂)) ts, I τ ≤ M * exp (lam * τ) := by
    intro τ hτ
    rcases le_or_gt τ T with hτT | hτT
    · exact (hwin τ ⟨by linarith [hτ.1], hτT⟩).le
    · rcases eq_or_lt_of_le hτ.2 with heq | hlt2
      · rw [heq, hIts]
      · have := hbefore τ hτT.le hlt2
        simp only [hD] at this
        linarith
  have hts0 : p.t₀ ≤ ts := hT.trans hTts
  have hE : HasDerivAt (fun t => M * exp (lam * t)) (M * (exp (lam * ts) * (lam * 1))) ts :=
    HasDerivAt.const_mul M (HasDerivAt.exp (HasDerivAt.const_mul lam (hasDerivAt_id' (x := ts))))
  have hDderiv : HasDerivWithinAt D (p.β * p.delayedIncidence G S I ts -
      (p.μ + p.d + p.α) * I ts - M * (exp (lam * ts) * (lam * 1))) (Ici ts) ts :=
    HasDerivWithinAt.sub (hsol.hasDerivWithinAt_I ts hts0) hE.hasDerivWithinAt
  have hDI := p.delayedIncidence_le G hG hSpos hIpos hM0.le hSbar
    (fun u hu => hS _ (by linarith [hu.2])) hhist
  have hneg : p.β * p.delayedIncidence G S I ts - (p.μ + p.d + p.α) * I ts -
      M * (exp (lam * ts) * (lam * 1)) < 0 := by
    rw [hIts]
    have he := exp_pos (lam * ts)
    have key : M * exp (lam * ts) * (p.β * Sbar * (p.laplace₁ (p.μv + lam) *
        p.laplace₂ (p.μ + lam)) - (p.μ + p.d + p.α) - lam) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hlam
    nlinarith [p.β_pos]
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hDderiv
  have hIci : Ici ts \ {ts} = Ioi ts := by
    ext x
    simp only [Set.mem_sdiff, mem_Ici, mem_singleton_iff, mem_Ioi]
    constructor
    · rintro ⟨h1, h2⟩
      exact lt_of_le_of_ne h1 (Ne.symm h2)
    · intro hx
      exact ⟨hx.le, hx.ne'⟩
  rw [hIci] at hslope
  have hev := hslope.eventually (gt_mem_nhds hneg)
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp hev
  obtain ⟨a, haA, hau⟩ := exists_lt_of_csInf_lt hA (show sInf A < u from hu)
  have hats : ts < a := by
    rcases eq_or_lt_of_le (csInf_le hAbdd haA) with heq | hlt3
    · exfalso
      have := haA.2
      rw [← heq] at this
      linarith
    · exact hlt3
  have hsl : slope D ts a < 0 := hsub ⟨hats, hau⟩
  rw [slope_def_field, hzero, sub_zero] at hsl
  have := haA.2
  have : 0 < D a / (a - ts) := div_pos this (by linarith)
  linarith

-- For every rate above `λ*`, eventually `log I(t) / t` is below it.
private theorem eventually_log_infected_div_le (hG : IsIncidence G) {S E I R : ℝ → ℝ}
    (h : p.IsPositiveSolution G S E I R) {lam' : ℝ} (hlam' : p.decayRate < lam') :
    ∀ᶠ t in atTop, log (I t) / t ≤ lam' := by
  have h' := (p.isPositiveSolution_def G S E I R).1 h
  set lam := (p.decayRate + lam') / 2 with hlam_def
  have hlam1 : p.decayRate < lam := by linarith
  have hlam2 : lam < lam' := by linarith
  have hφ := p.charFun_neg_of_decayRate_lt hlam1
  rw [charFun_def] at hφ
  set P := p.laplace₁ (p.μv + lam) * p.laplace₂ (p.μ + lam) with hP_def
  have hP : 0 ≤ P := mul_nonneg (p.laplace₁_nonneg _) (p.laplace₂_nonneg _)
  have hβ := p.β_pos
  set φ := p.β * P - (p.μ + p.d + p.α) - lam with hφ_def
  set ε := -φ / (p.β * P + 1) with hε_def
  have hβP : 0 ≤ p.β * P := by positivity
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  have hεP : p.β * (1 + ε) * P - (p.μ + p.d + p.α) - lam < 0 := by
    have h1 : ε * (p.β * P + 1) = -φ := by
      rw [hε_def]
      field_simp
    nlinarith
  -- eventually `S ≤ 1 + ε`
  obtain ⟨T₀, hT₀t, hT₀⟩ : ∃ T₀, p.t₀ ≤ T₀ ∧ ∀ t, T₀ ≤ t → S t ≤ 1 + ε := by
    have hμ := p.μ_pos
    have hexp : Tendsto (fun t => exp (-p.μ * (t - p.t₀))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t => t - p.t₀) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_id
      exact Real.tendsto_exp_atBot.comp (h1.const_mul_atTop_of_neg (by linarith))
    set N₀ := S p.t₀ + E p.t₀ + I p.t₀ + R p.t₀
    have hb : Tendsto (fun t => N₀ * exp (-p.μ * (t - p.t₀)) +
        p.B / p.μ * (1 - exp (-p.μ * (t - p.t₀)))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun t => N₀ * exp (-p.μ * (t - p.t₀))) atTop (𝓝 (N₀ * 0)) :=
        hexp.const_mul N₀
      have h2 : Tendsto (fun t => p.B / p.μ * (1 - exp (-p.μ * (t - p.t₀)))) atTop
          (𝓝 (p.B / p.μ * (1 - 0))) :=
        (tendsto_const_nhds.sub hexp).const_mul (p.B / p.μ)
      have hBμ : p.B / p.μ = 1 := by
        rw [p.B_eq]
        exact div_self hμ.ne'
      simpa [hBμ] using h1.add h2
    obtain ⟨T₁, hT₁⟩ :=
      eventually_atTop.1 (hb.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + ε)))
    refine ⟨max T₁ p.t₀, le_max_right _ _, fun t ht => ?_⟩
    have ht₀ : p.t₀ ≤ t := (le_max_right _ _).trans ht
    have hN := p.total_le G h le_rfl ht₀
    have hb' := hT₁ t ((le_max_left _ _).trans ht)
    have hE := (h'.2.2 t ht₀).1
    have hR := (h'.2.2 t ht₀).2
    have hI := (h'.2.1 t).2
    linarith
  obtain ⟨M, hM, hI⟩ := p.exists_infected_le_exp G hG h (T := max (T₀ + p.h₂) p.t₀)
    (Sbar := 1 + ε) (le_max_right _ _)
    (fun t ht => hT₀ t (by have := le_max_left (T₀ + p.h₂) p.t₀; linarith))
    (by nlinarith)
  filter_upwards [eventually_ge_atTop
    (max (max (T₀ + p.h₂) p.t₀) (max 1 (log M / (lam' - lam))))] with t ht
  have htT : max (T₀ + p.h₂) p.t₀ ≤ t := (le_max_left _ _).trans ht
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have htM : log M / (lam' - lam) ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  have ht0 : 0 < t := by linarith
  have hIt := hI t htT
  have hIpos := (h'.2.1 t).2
  have hlog : log (I t) ≤ log M + lam * t := by
    calc log (I t) ≤ log (M * exp (lam * t)) := log_le_log hIpos hIt
      _ = log M + lam * t := by rw [log_mul hM.ne' (exp_pos _).ne', log_exp]
  have hM' : log M ≤ (lam' - lam) * t := by
    rw [div_le_iff₀ (by linarith)] at htM
    linarith
  rw [div_le_iff₀ ht0]
  linarith

/-- **Exponential decay estimate.** Consider the vector-borne SEIRS model with host birth rate $B$,
natural death rate $\mu > 0$, disease death rate $d \ge 0$, recovery rate $\alpha \ge 0$, vector
death rate $\mu_v \ge 0$, effective contact rate $\beta > 0$, initial time $t_0 \ge 0$, bounds
$h_1, h_2 \ge t_0$ and probability densities $f_{T_1}$ on $[t_0, h_1]$ and $f_{T_2}$ on $[t_0, h_2]$
of the incubation periods $T_1$ in the vector and $T_2$ in the host, and an incidence function $G$.
Every positive solution $(S, E, I, R)$ satisfies

$$\limsup_{t \to \infty} \frac1t \log I(t) \le \lambda^\ast,$$

where $\lambda^\ast$ is the unique real root of

$$\lambda + \mu + d + \alpha = \beta \int_{t_0}^{h_2} \int_{t_0}^{h_1}
e^{-(\mu_v + \lambda) s - (\mu + \lambda) u} f_{T_1}(s) f_{T_2}(u)\, ds\, du.$$

Replacing the page's bound
$\beta \frac{B}{\mu} \mathbb E\big(e^{-(\mu_v T_1 + \mu T_2)}\big) - (\mu + d + \alpha)$ by
$\lambda^\ast$ is introduced here.

Source: derived here from the repository page
[Extinction in a vector-borne SEIRS model with random delays](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/vector-borne-disease-models/vector-borne-seirs-model-with-random-delays/extinction-and-permanence-in-a-vector-borne-seirs-model-with-random-delays.md),
which credits [Divine Wanduku and B. O. Oluyede, *Some asymptotic properties of SEIRS models with
nonlinear incidence and random delays* (Lemma 4.1 and Theorem 4.1)][wanduku2020some] (not read;
unverified). -/
theorem limsup_log_infected_div_le_decayRate (hG : IsIncidence G) {S E I R : ℝ → ℝ}
    (h : p.IsPositiveSolution G S E I R) :
    limsup (fun t => log (I t) / t) atTop ≤ p.decayRate := by
  have h' := (p.isPositiveSolution_def G S E I R).1 h
  set c := p.μ + p.d + p.α with hc_def
  have hc : 0 ≤ c := by
    have := p.μ_pos
    have := p.d_nonneg
    have := p.α_nonneg
    linarith
  have hI0 := (h'.2.1 p.t₀).2
  have hlow : ∀ᶠ t in atTop, -c - 1 ≤ log (I t) / t := by
    filter_upwards [eventually_ge_atTop (max (max p.t₀ 1) |log (I p.t₀) + c * p.t₀|)] with t ht
    have ht₀ : p.t₀ ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
    have ht1 : 1 ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
    have hta : |log (I p.t₀) + c * p.t₀| ≤ t := (le_max_right _ _).trans ht
    have hlog : log (I p.t₀) - c * (t - p.t₀) ≤ log (I t) := by
      have hge := p.infected_ge G hG h ht₀
      have := log_le_log (by positivity) hge
      rw [log_mul hI0.ne' (exp_pos _).ne', log_exp] at this
      linarith
    rw [le_div_iff₀ (by linarith)]
    have := neg_abs_le (log (I p.t₀) + c * p.t₀)
    nlinarith
  have hcob : IsCoboundedUnder (· ≤ ·) atTop (fun t => log (I t) / t) :=
    isCoboundedUnder_le_of_eventually_le atTop hlow
  refine le_of_forall_gt_imp_ge_of_dense fun lam' hlam' => ?_
  exact limsup_le_of_le hcob (p.eventually_log_infected_div_le G hG h hlam')

/-- **Lower bound for the decay rate.** For an effective contact rate $\beta > 0$, a natural death
rate $\mu > 0$, a disease death rate $d \ge 0$, a recovery rate $\alpha \ge 0$, a vector death rate
$\mu_v \ge 0$, a time $t_0 \ge 0$, bounds $h_1, h_2 \ge t_0$ and probability densities $f_{T_1}$ on
$[t_0, h_1]$ and $f_{T_2}$ on $[t_0, h_2]$ of the incubation periods $T_1$ in the vector and $T_2$
in the host, let $\lambda^\ast$ be the unique real root of

$$\lambda + \mu + d + \alpha = \beta \int_{t_0}^{h_2} \int_{t_0}^{h_1}
e^{-(\mu_v + \lambda) s - (\mu + \lambda) u} f_{T_1}(s) f_{T_2}(u)\, ds\, du.$$

If $\beta\, \mathbb E\big(e^{-(\mu_v T_1 + \mu T_2)}\big) < \mu + d + \alpha$, then
$\beta\, \mathbb E\big(e^{-(\mu_v T_1 + \mu T_2)}\big) - (\mu + d + \alpha) \le \lambda^\ast < 0$.

Source: derived here from the repository page
[Extinction in a vector-borne SEIRS model with random delays](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/vector-borne-disease-models/vector-borne-seirs-model-with-random-delays/extinction-and-permanence-in-a-vector-borne-seirs-model-with-random-delays.md),
which credits [Divine Wanduku and B. O. Oluyede, *Some asymptotic properties of SEIRS models with
nonlinear incidence and random delays* (Lemma 4.1 and Theorem 4.1)][wanduku2020some] (not read;
unverified). -/
theorem survivalBound_le_decayRate (hβE : p.β * p.expectedSurvival < p.μ + p.d + p.α) :
    p.β * p.expectedSurvival - (p.μ + p.d + p.α) ≤ p.decayRate ∧ p.decayRate < 0 := by
  set b := p.β * p.expectedSurvival - (p.μ + p.d + p.α) with hb
  have hb0 : b < 0 := by linarith
  have hneg : p.decayRate < 0 := by
    by_contra hcon
    push Not at hcon
    have h1 := p.charFun_strictAnti.antitone hcon
    rw [p.charFun_decayRate, charFun_zero] at h1
    linarith
  refine ⟨?_, hneg⟩
  by_contra hcon
  push Not at hcon
  have h1 := p.charFun_strictAnti hcon
  rw [p.charFun_decayRate, charFun_def] at h1
  have h2 := p.laplace₁_antitone (by linarith : p.μv + b ≤ p.μv)
  have h3 := p.laplace₂_antitone (by linarith : p.μ + b ≤ p.μ)
  have h4 := p.laplace₁_nonneg p.μv
  have h5 := p.laplace₂_nonneg p.μ
  have h6 : p.laplace₁ p.μv * p.laplace₂ p.μ ≤ p.laplace₁ (p.μv + b) * p.laplace₂ (p.μ + b) :=
    mul_le_mul h2 h3 h5 (h4.trans h2)
  have h7 := p.expectedSurvival_eq
  nlinarith [p.β_pos]

-- Either condition of the extinction theorem gives `β E < μ + d + α`.
theorem beta_mul_expectedSurvival_lt (hR : p.basicReproductionNumber < 1 ∨
    (1 ≤ p.basicReproductionNumber ∧ p.expectedSurvival < 1 / p.basicReproductionNumber)) :
    p.β * p.expectedSurvival < p.μ + p.d + p.α := by
  have hc : 0 < p.μ + p.d + p.α := by
    have := p.μ_pos
    have := p.d_nonneg
    have := p.α_nonneg
    linarith
  have hβ := p.β_pos
  have hE := p.expectedSurvival_mem_Ioc
  rw [basicReproductionNumber_def] at hR
  rcases hR with hR | ⟨-, hR⟩
  · rw [div_lt_one hc] at hR
    nlinarith [hE.2]
  · rw [one_div, inv_div, lt_div_iff₀ hβ] at hR
    linarith

/-- **Extinction.** Consider the vector-borne SEIRS model with natural death rate $\mu > 0$, disease
death rate $d \ge 0$, recovery rate $\alpha \ge 0$, vector death rate $\mu_v \ge 0$, effective
contact rate $\beta > 0$ and incubation periods $T_1$ in the vector and $T_2$ in the host, with
constant-delay basic reproduction number $R_0^\ast = \beta / (\mu + d + \alpha)$ and expected
survival probability rate $\mathbb E\big(e^{-(\mu_v T_1 + \mu T_2)}\big)$ of the parasite, and an
incidence function $G$. For a positive solution $(S, E, I, R)$, if either $R_0^\ast < 1$, or
$R_0^\ast \ge 1$ and $\mathbb E\big(e^{-(\mu_v T_1 + \mu T_2)}\big) < 1/R_0^\ast$, then
$\limsup_{t \to \infty} \frac1t \log I(t) < -\lambda$ for some $\lambda > 0$, and $I(t) \to 0$ as
$t \to \infty$.

Source: as stated on the repository page
[Extinction in a vector-borne SEIRS model with random delays](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/vector-borne-disease-models/vector-borne-seirs-model-with-random-delays/extinction-and-permanence-in-a-vector-borne-seirs-model-with-random-delays.md),
which credits [Divine Wanduku and B. O. Oluyede, *Some asymptotic properties of SEIRS models with
nonlinear incidence and random delays* (Lemma 4.1 and Theorem 4.1)][wanduku2020some] (not read;
unverified). -/
theorem exists_limsup_log_infected_div_lt (hG : IsIncidence G) {S E I R : ℝ → ℝ}
    (h : p.IsPositiveSolution G S E I R)
    (hR : p.basicReproductionNumber < 1 ∨
      (1 ≤ p.basicReproductionNumber ∧ p.expectedSurvival < 1 / p.basicReproductionNumber)) :
    ∃ lam > 0, limsup (fun t => log (I t) / t) atTop < -lam ∧ Tendsto I atTop (𝓝 0) := by
  have h' := (p.isPositiveSolution_def G S E I R).1 h
  have hneg := (p.survivalBound_le_decayRate (p.beta_mul_expectedSurvival_lt hR)).2
  refine ⟨-p.decayRate / 2, by linarith, ?_, ?_⟩
  · exact (p.limsup_log_infected_div_le_decayRate G hG h).trans_lt (by linarith)
  · have hev := p.eventually_log_infected_div_le G hG h (lam' := p.decayRate / 2) (by linarith)
    have hexp : Tendsto (fun t => exp (p.decayRate / 2 * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
      (Eventually.of_forall fun t => (h'.2.1 t).2.le) ?_
    filter_upwards [hev, eventually_gt_atTop 0] with t ht ht0
    have hIt := (h'.2.1 t).2
    rw [div_le_iff₀ ht0] at ht
    calc I t = exp (log (I t)) := (exp_log hIt).symm
      _ ≤ exp (p.decayRate / 2 * t) := exp_le_exp.2 (by linarith)

end Parameters

end Domains.Biology.Epidemiology.VectorBorneSEIRS
