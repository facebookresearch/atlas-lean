/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.VectorBorneSEIRS.Extinction
public import MathlibExt.Dynamics.DelayEquilibriumStability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Filter.IsBounded
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Susceptibles under extinction in the vector-borne SEIRS model with random delays

The behaviour of the susceptible hosts of the vector-borne SEIRS model with random delays when the
expected survival probability of the parasite over its life cycle is below the inverse of the
constant-delay basic reproduction number.

## Main results

* If $R_0^\ast < 1$, or $R_0^\ast \ge 1$ and $\mathbb E(e^{-(\mu_v T_1 + \mu T_2)}) < 1/R_0^\ast$,
  then for an incidence function $G$ and a positive solution
  $\frac1t \int_{t_0}^t S(\xi)\, d\xi \to B/\mu$.
* Under the same conditions, for an incidence function $G$, the disease-free equilibrium
  $(S, I) = (1, 0)$ is Lyapunov stable.
-/

public section

open MeasureTheory Set Filter Real
open scoped Topology

namespace Domains.Biology.Epidemiology.VectorBorneSEIRS

namespace Parameters

variable (p : Parameters) (G : ℝ → ℝ)

theorem force_nonneg (hG : IsIncidence G) {I : ℝ → ℝ} (hI : ∀ t, 0 < I t) (t : ℝ) :
    0 ≤ p.force G I t := by
  rw [force_def]
  refine intervalIntegral.integral_nonneg p.t₀_le_h₁ fun s hs => ?_
  have h1 := p.f₁_nonneg s hs
  have h2 := hG.nonneg (hI (t - s)).le
  positivity

-- If `I ≤ K` on the delay window, the force of infection is at most `K`.
private theorem force_le (hG : IsIncidence G) {I : ℝ → ℝ} (hI : ∀ t, 0 < I t) {t K : ℝ}
    (hK : 0 ≤ K) (hle : ∀ s ∈ Icc p.t₀ p.h₁, I (t - s) ≤ K) : p.force G I t ≤ K := by
  have hK1 : ∫ s in p.t₀..p.h₁, p.f₁ s * K = K := by
    rw [intervalIntegral.integral_mul_const, p.f₁_integral, one_mul]
  rw [force_def]
  -- an integrand that is not integrable has integral `0`
  by_cases hint : IntervalIntegrable (fun s => p.f₁ s * exp (-(p.μv * s)) * G (I (t - s))) volume
      p.t₀ p.h₁
  swap
  · rw [intervalIntegral.integral_undef hint]
    exact hK
  have h := intervalIntegral.integral_mono_on p.t₀_le_h₁ hint (p.f₁_integrable.mul_const K)
    fun s hs => by
      have hs0 : 0 ≤ s := p.t₀_nonneg.trans hs.1
      have h1 : exp (-(p.μv * s)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [p.μv_nonneg])
      have h2 : G (I (t - s)) ≤ K := (hG.le_self _ (hI _).le).trans (hle s hs)
      have h3 := hG.nonneg (hI (t - s)).le
      have h4 := p.f₁_nonneg s hs
      calc p.f₁ s * exp (-(p.μv * s)) * G (I (t - s)) ≤ p.f₁ s * 1 * K := by
            gcongr
        _ = p.f₁ s * K := by ring
  rw [hK1] at h
  exact h

theorem immunityReturn_nonneg {I : ℝ → ℝ} (hI : ∀ t, 0 < I t) (t : ℝ) :
    0 ≤ p.immunityReturn I t := by
  rw [immunityReturn_def]
  refine setIntegral_nonneg measurableSet_Ioi fun r hr => ?_
  have h1 := p.f₃_nonneg r hr
  have h2 := (hI (t - r)).le
  positivity

-- If `0 < I ≤ K` on `(-∞, t - t₀)`, the return from immunity is at most `K`.
private theorem immunityReturn_le {I : ℝ → ℝ} (hI : ∀ t, 0 < I t) {t K : ℝ} (hK : 0 ≤ K)
    (hle : ∀ r ∈ Ioi p.t₀, I (t - r) ≤ K) : p.immunityReturn I t ≤ K := by
  rw [immunityReturn_def]
  have hint : ∫ r in Ioi p.t₀, p.f₃ r * K = K := by
    rw [integral_mul_const, p.f₃_integral, one_mul]
  by_cases hf : IntegrableOn (fun r => p.f₃ r * exp (-(p.μ * r)) * I (t - r)) (Ioi p.t₀)
  · calc (∫ r in Ioi p.t₀, p.f₃ r * exp (-(p.μ * r)) * I (t - r)) ≤
          ∫ r in Ioi p.t₀, p.f₃ r * K :=
          setIntegral_mono_on hf (p.f₃_integrable.mul_const K) measurableSet_Ioi fun r hr => by
            have hr0 : 0 ≤ r := p.t₀_nonneg.trans (le_of_lt hr)
            have h1 : exp (-(p.μ * r)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [p.μ_pos])
            have h2 := p.f₃_nonneg r hr
            have h3 := (hI (t - r)).le
            have h4 := hle r hr
            calc p.f₃ r * exp (-(p.μ * r)) * I (t - r) ≤ p.f₃ r * 1 * K := by
                  gcongr
              _ = p.f₃ r * K := by ring
      _ = K := hint
  · rw [integral_undef hf]
    exact hK

-- A positive solution whose infectious hosts tend to `0` has bounded infectious hosts.
private theorem exists_infected_le {S E I R : ℝ → ℝ} (h : p.IsPositiveSolution G S E I R)
    (hI : Tendsto I atTop (𝓝 0)) : ∃ K, 0 ≤ K ∧ ∀ t, I t ≤ K := by
  have h' := (p.isPositiveSolution_def G S E I R).1 h
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hI.eventually (gt_mem_nhds one_pos))
  obtain ⟨K₁, hK₁⟩ := h'.1.bddAbove_history
  obtain ⟨K₂, hK₂⟩ := (isCompact_Icc (a := p.t₀) (b := T)).bddAbove_image
    h'.1.continuous_I.continuousOn
  refine ⟨max (max K₁ K₂) 1, le_max_of_le_right zero_le_one, fun t => ?_⟩
  rcases le_or_gt t p.t₀ with ht | ht
  · have h1 : |I t| ≤ K₁ := hK₁ (mem_image_of_mem _ (mem_Iic.2 ht))
    have h2 := le_abs_self (I t)
    have h3 := le_max_left K₁ K₂
    have h4 := le_max_left (max K₁ K₂) 1
    linarith
  · rcases le_or_gt t T with ht' | ht'
    · have h1 := hK₂ (mem_image_of_mem _ ⟨ht.le, ht'⟩)
      have h3 := le_max_right K₁ K₂
      have h4 := le_max_left (max K₁ K₂) 1
      linarith
    · have h1 := hT t ht'.le
      have h4 := le_max_right (max K₁ K₂) 1
      linarith

-- The force of infection tends to `0` when the infectious hosts do.
private theorem tendsto_force (hG : IsIncidence G) {I : ℝ → ℝ} (hpos : ∀ t, 0 < I t)
    (hI : Tendsto I atTop (𝓝 0)) : Tendsto (p.force G I) atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun t => ha.trans_le (p.force_nonneg G hG hpos t),
    fun a ha => ?_⟩
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hI.eventually (gt_mem_nhds (half_pos ha)))
  refine eventually_atTop.2 ⟨T + p.h₁, fun t ht => ?_⟩
  have := p.force_le G hG hpos (half_pos ha).le fun s hs => (hT _ (by linarith [hs.2])).le
  linarith

-- The return from immunity tends to `0` when the infectious hosts do.
private theorem tendsto_immunityReturn {S E I R : ℝ → ℝ} (h : p.IsPositiveSolution G S E I R)
    (hI : Tendsto I atTop (𝓝 0)) : Tendsto (p.immunityReturn I) atTop (𝓝 0) := by
  have h' := (p.isPositiveSolution_def G S E I R).1 h
  obtain ⟨K, hK, hIK⟩ := p.exists_infected_le G h hI
  have hpos : ∀ t, 0 < I t := fun t => (h'.2.1 t).2
  have hcI := h'.1.continuous_I
  have hmeas : ∀ t, AEStronglyMeasurable (fun r => p.f₃ r * exp (-(p.μ * r)) * I (t - r))
      (volume.restrict (Ioi p.t₀)) := by
    intro t
    have hc : Continuous fun r => exp (-(p.μ * r)) * I (t - r) := by fun_prop
    have := p.f₃_integrable.aestronglyMeasurable.mul hc.aestronglyMeasurable
    refine this.congr (Eventually.of_forall fun r => ?_)
    simp only [Pi.mul_apply]
    ring
  have hbound : ∀ t, ∀ᵐ r ∂(volume.restrict (Ioi p.t₀)),
      ‖p.f₃ r * exp (-(p.μ * r)) * I (t - r)‖ ≤ p.f₃ r * K := by
    intro t
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_
    have hr0 : 0 ≤ r := p.t₀_nonneg.trans (le_of_lt hr)
    have h1 : exp (-(p.μ * r)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [p.μ_pos])
    have h2 := p.f₃_nonneg r hr
    have h3 := (hpos (t - r)).le
    have h4 := hIK (t - r)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc p.f₃ r * exp (-(p.μ * r)) * I (t - r) ≤ p.f₃ r * 1 * K := by
          gcongr
      _ = p.f₃ r * K := by ring
  have hlim : ∀ᵐ r ∂(volume.restrict (Ioi p.t₀)),
      Tendsto (fun t => p.f₃ r * exp (-(p.μ * r)) * I (t - r)) atTop (𝓝 0) := by
    refine Eventually.of_forall fun r => ?_
    have : Tendsto (fun t => I (t - r)) atTop (𝓝 0) :=
      hI.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
    simpa using this.const_mul (p.f₃ r * exp (-(p.μ * r)))
  have := tendsto_integral_filter_of_dominated_convergence (fun r => p.f₃ r * K)
    (Eventually.of_forall hmeas) (Eventually.of_forall hbound) (p.f₃_integrable.mul_const K) hlim
  simpa [funext (p.immunityReturn_def I)] using this

-- The susceptibles tend to `1` when the infectious hosts tend to `0`.
private theorem tendsto_susceptible (hG : IsIncidence G) {S E I R : ℝ → ℝ}
    (h : p.IsPositiveSolution G S E I R) (hI : Tendsto I atTop (𝓝 0)) :
    Tendsto S atTop (𝓝 1) := by
  have h' := (p.isPositiveSolution_def G S E I R).1 h
  have hμ := p.μ_pos
  have hβ := p.β_pos
  have hpos : ∀ t, 0 < I t := fun t => (h'.2.1 t).2
  have hSpos : ∀ t, 0 < S t := fun t => (h'.2.1 t).1
  have hBμ : p.B / p.μ = 1 := by
    rw [p.B_eq]
    exact div_self hμ.ne'
  set N₀ := S p.t₀ + E p.t₀ + I p.t₀ + R p.t₀
  have hSle : ∀ t, p.t₀ ≤ t → S t ≤ max N₀ 1 := by
    intro t ht
    have hN := p.total_le G h le_rfl ht
    rw [hBμ] at hN
    have he := exp_pos (-p.μ * (t - p.t₀))
    have he1 : exp (-p.μ * (t - p.t₀)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
    have hE := (h'.2.2 t ht).1
    have hR := (h'.2.2 t ht).2
    have hI' := hpos t
    have h1 := le_max_left N₀ 1
    have h2 := le_max_right N₀ 1
    have : N₀ * exp (-p.μ * (t - p.t₀)) + 1 * (1 - exp (-p.μ * (t - p.t₀))) ≤ max N₀ 1 := by
      nlinarith
    linarith
  set g := fun t => -(p.β * S t * p.force G I t) + p.α * p.immunityReturn I t with hg
  have hg0 : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => p.force G I t * S t) atTop (𝓝 0) := by
      refine (p.tendsto_force G hG hpos hI).zero_mul_isBoundedUnder_le ⟨max N₀ 1, ?_⟩
      exact eventually_map.2 (eventually_atTop.2 ⟨p.t₀, fun t ht => by
        simpa [Real.norm_eq_abs, abs_of_pos (hSpos t)] using hSle t ht⟩)
    have h2 := p.tendsto_immunityReturn G h hI
    have h3 := (h1.const_mul (-p.β)).add (h2.const_mul p.α)
    simp only [mul_zero, add_zero] at h3
    refine h3.congr fun t => ?_
    simp only [hg]
    ring
  have hderiv : ∀ t, p.t₀ ≤ t → HasDerivWithinAt S (p.μ - p.μ * S t + g t) (Ici t) t := by
    intro t ht
    refine (h'.1.hasDerivWithinAt_S t ht).congr_deriv ?_
    simp only [hg, p.B_eq]
    ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1
    (hg0.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < p.μ * ε / 2)))
  set T := max T₁ p.t₀ with hT
  have hTt₀ : p.t₀ ≤ T := le_max_right _ _
  have hgT : ∀ x, T ≤ x → |g x| < p.μ * ε / 2 := fun x hx => by
    have := hT₁ x ((le_max_left _ _).trans hx)
    rwa [Real.dist_eq, sub_zero] at this
  have hexp : Tendsto (fun t => |S T - 1| * exp (-p.μ * (t - T))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => t - T) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp
      (h1.const_mul_atTop_of_neg (by linarith : -p.μ < 0))).const_mul |S T - 1|
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 (hexp.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨max T T₂, fun t ht => ?_⟩
  have htT : T ≤ t := (le_max_left _ _).trans ht
  have hsmall := hT₂ t ((le_max_right _ _).trans ht)
  have hK : -p.μ ≠ 0 := by linarith
  have hup := le_gronwallBound_of_liminf_deriv_right_le (f := fun τ => S τ - 1)
    (f' := fun τ => p.μ - p.μ * S τ + g τ) (δ := S T - 1) (K := -p.μ) (ε := p.μ * ε / 2)
    (a := T) (b := t) (h'.1.continuous_S.sub continuous_const).continuousOn
    (fun x hx _r hr => ((hderiv x (hTt₀.trans hx.1)).sub_const 1).liminf_right_slope_le hr)
    le_rfl (fun x hx => by
      show p.μ - p.μ * S x + g x ≤ -p.μ * (S x - 1) + p.μ * ε / 2
      have := hgT x hx.1
      have := le_abs_self (g x)
      linarith) t ⟨htT, le_rfl⟩
  have hlo := le_gronwallBound_of_liminf_deriv_right_le (f := fun τ => 1 - S τ)
    (f' := fun τ => -(p.μ - p.μ * S τ + g τ)) (δ := 1 - S T) (K := -p.μ) (ε := p.μ * ε / 2)
    (a := T) (b := t) (continuous_const.sub h'.1.continuous_S).continuousOn
    (fun x hx _r hr => ((hderiv x (hTt₀.trans hx.1)).const_sub 1).liminf_right_slope_le hr)
    le_rfl (fun x hx => by
      show -(p.μ - p.μ * S x + g x) ≤ -p.μ * (1 - S x) + p.μ * ε / 2
      have := hgT x hx.1
      have := neg_abs_le (g x)
      linarith) t ⟨htT, le_rfl⟩
  rw [gronwallBound_of_K_ne_0 hK] at hup hlo
  have he := exp_pos (-p.μ * (t - T))
  have he1 : exp (-p.μ * (t - T)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  have hab1 := le_abs_self (S T - 1)
  have hab2 := neg_abs_le (S T - 1)
  have hq : p.μ * ε / 2 / -p.μ = -(ε / 2) := by
    field_simp
  simp only [hq] at hup hlo
  rw [Real.dist_eq, abs_lt]
  constructor <;> nlinarith

/-- **Susceptibles in the mean under extinction.** Consider the vector-borne SEIRS model with host
birth rate $B$, natural death rate $\mu > 0$, disease death rate $d \ge 0$, recovery rate
$\alpha \ge 0$, vector death rate $\mu_v \ge 0$, effective contact rate $\beta > 0$, initial time
$t_0$ and incubation periods $T_1$ in the vector and $T_2$ in the host, with constant-delay basic
reproduction number $R_0^\ast = \beta / (\mu + d + \alpha)$ and expected survival probability rate
$\mathbb E\big(e^{-(\mu_v T_1 + \mu T_2)}\big)$ of the parasite, and an incidence function $G$. For
a positive solution $(S, E, I, R)$, if either $R_0^\ast < 1$, or $R_0^\ast \ge 1$ and
$\mathbb E\big(e^{-(\mu_v T_1 + \mu T_2)}\big) < 1/R_0^\ast$, then

$$\lim_{t \to \infty} \frac1t \int_{t_0}^t S(\xi)\, d\xi = \frac{B}{\mu}.$$

Source: as stated on the repository page
[Extinction in a vector-borne SEIRS model with random delays](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/vector-borne-disease-models/vector-borne-seirs-model-with-random-delays/extinction-and-permanence-in-a-vector-borne-seirs-model-with-random-delays.md),
which credits [Divine Wanduku and B. O. Oluyede, *Some asymptotic properties of SEIRS models with
nonlinear incidence and random delays* (Theorem 4.1)][wanduku2020some] (not read; unverified). -/
theorem tendsto_average_susceptible (hG : IsIncidence G) {S E I R : ℝ → ℝ}
    (h : p.IsPositiveSolution G S E I R)
    (hR : p.basicReproductionNumber < 1 ∨
      (1 ≤ p.basicReproductionNumber ∧ p.expectedSurvival < 1 / p.basicReproductionNumber)) :
    Tendsto (fun t => 1 / t * ∫ ξ in p.t₀..t, S ξ) atTop (𝓝 (p.B / p.μ)) := by
  have h' := (p.isPositiveSolution_def G S E I R).1 h
  obtain ⟨-, -, -, hI⟩ := p.exists_limsup_log_infected_div_lt G hG h hR
  have hS := p.tendsto_susceptible G hG h hI
  have hBμ : p.B / p.μ = 1 := by
    rw [p.B_eq]
    exact div_self p.μ_pos.ne'
  have hcont := h'.1.continuous_S
  rw [hBμ, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.1 hS (ε / 2) (half_pos hε)
  set T := max T₁ p.t₀ with hT
  have hT0 : 0 ≤ T := p.t₀_nonneg.trans (le_max_right _ _)
  set C := (∫ ξ in p.t₀..T, S ξ) - T with hC
  refine ⟨max (max T 1) (2 * |C| / ε + 1), fun t ht => ?_⟩
  have htT : T ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have ht1 : 1 ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have htC : 2 * |C| / ε + 1 ≤ t := (le_max_right _ _).trans ht
  have ht0 : 0 < t := by linarith
  have hsplit : ∫ ξ in p.t₀..t, S ξ = (∫ ξ in p.t₀..T, S ξ) + ∫ ξ in T..t, S ξ :=
    (intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)).symm
  have hsub : ∫ ξ in T..t, S ξ = (∫ ξ in T..t, (S ξ - 1)) + (t - T) := by
    rw [intervalIntegral.integral_sub (hcont.intervalIntegrable _ _) intervalIntegrable_const]
    simp
  have hX : |∫ ξ in T..t, (S ξ - 1)| ≤ ε / 2 * |t - T| := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := T) (b := t)
      (f := fun ξ => S ξ - 1) (C := ε / 2) fun ξ hξ => by
        rw [uIoc_of_le htT] at hξ
        have := hT₁ ξ ((le_max_left _ _).trans hξ.1.le)
        rw [Real.dist_eq] at this
        rw [Real.norm_eq_abs]
        exact this.le
    simpa [Real.norm_eq_abs] using this
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ t - T)] at hX
  have hCt : 2 * |C| < ε * t := by
    rw [div_add_one hε.ne', div_le_iff₀ hε] at htC
    linarith
  set X := ∫ ξ in T..t, (S ξ - 1)
  have hval : (1 / t * ∫ ξ in p.t₀..t, S ξ) - 1 = (C + X) / t := by
    rw [hsplit, hsub, hC]
    field_simp
    ring
  rw [Real.dist_eq, hval, abs_div, abs_of_pos ht0, div_lt_iff₀ ht0]
  have h1 := abs_add_le C X
  have h2 := abs_nonneg C
  nlinarith

-- A function with right derivative `f'` at `x`, `f x ≤ 0`, and `f' < 0` when `f x = 0`, is
-- negative just after `x`.
private theorem eventually_neg {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivWithinAt f f' (Ici x) x)
    (hx : f x ≤ 0) (hd : f x = 0 → f' < 0) : ∀ᶠ t in 𝓝[>] x, f t < 0 := by
  rcases hx.lt_or_eq with hlt | heq
  · have := hf.continuousWithinAt.eventually (gt_mem_nhds hlt)
    exact nhdsWithin_mono _ Ioi_subset_Ici_self this
  · have hneg := hd heq
    have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hf
    have hIci : Ici x \ {x} = Ioi x := by
      ext y
      simp only [Set.mem_sdiff, mem_Ici, mem_singleton_iff, mem_Ioi]
      constructor
      · rintro ⟨h1, h2⟩
        exact lt_of_le_of_ne h1 (Ne.symm h2)
      · intro hy
        exact ⟨hy.le, hy.ne'⟩
    rw [hIci] at hslope
    filter_upwards [hslope.eventually (gt_mem_nhds hneg), self_mem_nhdsWithin] with t ht htx
    rw [slope_def_field, heq, sub_zero] at ht
    have htx' : 0 < t - x := sub_pos.2 htx
    have := (div_lt_iff₀ htx').1 ht
    linarith

-- The joint barrier near the disease-free equilibrium: from a history with `|S - 1| < δ` and
-- `I < δ`, the infectious hosts stay below `M e^{λ t}`, `M = δ e^{-λ t₀}`, and the susceptibles
-- below `1 + η`.
private theorem stability_barrier (hG : IsIncidence G) {S E I R : ℝ → ℝ}
    (h : p.IsPositiveSolution G S E I R) {lam η δ : ℝ} (hlam0 : lam < 0) (hδ : 0 < δ)
    (hηP : p.β * (1 + η) * (p.laplace₁ (p.μv + lam) * p.laplace₂ (p.μ + lam)) -
      (p.μ + p.d + p.α) - lam < 0)
    (hαδ : p.α * δ < p.μ * η) (hδη : δ ≤ η / 2)
    (hhist' : ∀ τ, τ ≤ p.t₀ → |S τ - 1| < δ ∧ I τ < δ) :
    ∀ τ, p.t₀ ≤ τ → I τ ≤ δ * exp (-(lam * p.t₀)) * exp (lam * τ) ∧ S τ ≤ 1 + η := by
  have hβ := p.β_pos
  have hα := p.α_nonneg
  have hη : 0 < η := by linarith
  set P := p.laplace₁ (p.μv + lam) * p.laplace₂ (p.μ + lam) with hP_def
  obtain ⟨hsol, hSI, -⟩ := (p.isPositiveSolution_def G S E I R).1 h
  have hSpos : ∀ τ, 0 < S τ := fun τ => (hSI τ).1
  have hIpos : ∀ τ, 0 < I τ := fun τ => (hSI τ).2
  set M := δ * exp (-(lam * p.t₀)) with hM_def
  have hM0 : 0 < M := by positivity
  have hMexp : ∀ τ, M * exp (lam * τ) = δ * exp (lam * (τ - p.t₀)) := by
    intro τ
    rw [hM_def, mul_assoc, ← exp_add]
    congr 2
    ring
  have hMle : ∀ τ, p.t₀ ≤ τ → M * exp (lam * τ) ≤ δ := by
    intro τ hτ
    rw [hMexp]
    have : exp (lam * (τ - p.t₀)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
    nlinarith
  have hMge : ∀ τ, τ ≤ p.t₀ → δ ≤ M * exp (lam * τ) := by
    intro τ hτ
    rw [hMexp]
    have : 1 ≤ exp (lam * (τ - p.t₀)) := one_le_exp (by nlinarith)
    nlinarith
  by_contra hcon
  push Not at hcon
  obtain ⟨τ₁, hτ₁, hbad⟩ := hcon
  set A := {τ | p.t₀ ≤ τ ∧ (M * exp (lam * τ) < I τ ∨ 1 + η < S τ)} with hA_def
  have hA : A.Nonempty := by
    by_cases hc : I τ₁ ≤ M * exp (lam * τ₁)
    · exact ⟨τ₁, hτ₁, Or.inr (hbad hc)⟩
    · exact ⟨τ₁, hτ₁, Or.inl (not_le.1 hc)⟩
  have hAbdd : BddBelow A := ⟨p.t₀, fun τ hτ => hτ.1⟩
  set ts := sInf A with hts
  have hts0 : p.t₀ ≤ ts := le_csInf hA fun τ hτ => hτ.1
  have hbefore : ∀ τ, p.t₀ ≤ τ → τ < ts → I τ ≤ M * exp (lam * τ) ∧ S τ ≤ 1 + η := by
    intro τ hτ hτts
    by_contra hc
    rw [not_and_or, not_le, not_le] at hc
    exact absurd (csInf_le hAbdd ⟨hτ, hc⟩) (not_le.2 hτts)
  set D₁ : ℝ → ℝ := fun τ => I τ - M * exp (lam * τ) with hD₁
  set D₂ : ℝ → ℝ := fun τ => S τ - (1 + η) with hD₂
  have hD₁c : Continuous D₁ := hsol.continuous_I.sub (by fun_prop)
  have hD₂c : Continuous D₂ := hsol.continuous_S.sub continuous_const
  have hat : D₁ ts ≤ 0 ∧ D₂ ts ≤ 0 := by
    rcases eq_or_lt_of_le hts0 with heq | hlt
    · rw [← heq]
      obtain ⟨h1, h2⟩ := hhist' p.t₀ le_rfl
      have h3 := hMge p.t₀ le_rfl
      have h4 := le_abs_self (S p.t₀ - 1)
      constructor
      · simp only [hD₁]
        linarith
      · simp only [hD₂]
        linarith
    · have hev : ∀ᶠ τ in 𝓝[<] ts, D₁ τ ≤ 0 ∧ D₂ τ ≤ 0 := by
        filter_upwards [Ioo_mem_nhdsLT hlt] with τ hτ
        obtain ⟨h1, h2⟩ := hbefore τ hτ.1.le hτ.2
        exact ⟨by simp only [hD₁]; linarith, by simp only [hD₂]; linarith⟩
      exact ⟨le_of_tendsto hD₁c.continuousWithinAt.tendsto (hev.mono fun _ h => h.1),
        le_of_tendsto hD₂c.continuousWithinAt.tendsto (hev.mono fun _ h => h.2)⟩
  have hIle : ∀ τ, τ ≤ ts → I τ ≤ M * exp (lam * τ) := by
    intro τ hτ
    rcases le_or_gt τ p.t₀ with h1 | h1
    · exact (hhist' τ h1).2.le.trans (hMge τ h1)
    · rcases eq_or_lt_of_le hτ with h2 | h2
      · rw [h2]
        have := hat.1
        simp only [hD₁] at this
        linarith
      · exact (hbefore τ h1.le h2).1
  have hSle : ∀ τ, τ ≤ ts → S τ ≤ 1 + η := by
    intro τ hτ
    rcases le_or_gt τ p.t₀ with h1 | h1
    · have h2 := (hhist' τ h1).1
      have h3 := le_abs_self (S τ - 1)
      linarith
    · rcases eq_or_lt_of_le hτ with h2 | h2
      · rw [h2]
        have := hat.2
        simp only [hD₂] at this
        linarith
      · exact (hbefore τ h1.le h2).2
  have hIδ : ∀ τ, τ ≤ ts → I τ ≤ δ := by
    intro τ hτ
    rcases le_or_gt τ p.t₀ with h1 | h1
    · exact (hhist' τ h1).2.le
    · exact (hIle τ hτ).trans (hMle τ h1.le)
  have hE : HasDerivAt (fun τ => M * exp (lam * τ)) (M * (exp (lam * ts) * (lam * 1))) ts :=
    HasDerivAt.const_mul M (HasDerivAt.exp (HasDerivAt.const_mul lam (hasDerivAt_id' (x := ts))))
  have hD₁d : HasDerivWithinAt D₁ (p.β * p.delayedIncidence G S I ts -
      (p.μ + p.d + p.α) * I ts - M * (exp (lam * ts) * (lam * 1))) (Ici ts) ts :=
    HasDerivWithinAt.sub (hsol.hasDerivWithinAt_I ts hts0) hE.hasDerivWithinAt
  have hD₂d : HasDerivWithinAt D₂ (p.B - p.β * S ts * p.force G I ts - p.μ * S ts +
      p.α * p.immunityReturn I ts) (Ici ts) ts :=
    (hsol.hasDerivWithinAt_S ts hts0).sub_const (1 + η)
  have hev₁ : ∀ᶠ τ in 𝓝[>] ts, D₁ τ < 0 := eventually_neg hD₁d hat.1 fun hz => by
    have hIts : I ts = M * exp (lam * ts) := by
      simp only [hD₁] at hz
      linarith
    have hDI := p.delayedIncidence_le G hG hSpos hIpos hM0.le (by linarith : (0 : ℝ) ≤ 1 + η)
      (fun u hu => hSle _ (by linarith [p.t₀_nonneg.trans hu.1])) (fun τ hτ => hIle τ hτ.2)
    have hβDI := mul_le_mul_of_nonneg_left hDI hβ.le
    rw [hIts]
    have he := exp_pos (lam * ts)
    have key : M * exp (lam * ts) * (p.β * (1 + η) * P - (p.μ + p.d + p.α) - lam) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hηP
    nlinarith
  have hev₂ : ∀ᶠ τ in 𝓝[>] ts, D₂ τ < 0 := eventually_neg hD₂d hat.2 fun hz => by
    have hSts : S ts = 1 + η := by
      simp only [hD₂] at hz
      linarith
    have hF := p.force_nonneg G hG hIpos ts
    have hRet := p.immunityReturn_le hIpos (t := ts) hδ.le
      fun r hr => hIδ _ (by linarith [p.t₀_nonneg.trans (le_of_lt hr)])
    rw [hSts, p.B_eq]
    have h1 := mul_nonneg (mul_nonneg hβ.le (by linarith : (0 : ℝ) ≤ 1 + η)) hF
    have h2 := mul_le_mul_of_nonneg_left hRet hα
    nlinarith
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp (hev₁.and hev₂)
  obtain ⟨a, haA, hau⟩ := exists_lt_of_csInf_lt hA (show sInf A < u from hu)
  have hats : ts < a := by
    rcases eq_or_lt_of_le (csInf_le hAbdd haA) with heq | hlt
    · exfalso
      have h2 := haA.2
      rw [← heq] at h2
      rcases h2 with h2 | h2
      · have := hat.1
        simp only [hD₁] at this
        linarith
      · have := hat.2
        simp only [hD₂] at this
        linarith
    · exact hlt
  obtain ⟨h1, h2⟩ := hsub ⟨hats, hau⟩
  rcases haA.2 with h3 | h3
  · simp only [hD₁] at h1
    linarith
  · simp only [hD₂] at h2
    linarith

-- Once `I ≤ δ` and `S ≤ 1 + η`, the susceptibles stay above `1 - ε / 2`.
private theorem stability_lower (hG : IsIncidence G) {S E I R : ℝ → ℝ}
    (h : p.IsPositiveSolution G S E I R) {η δ ε : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hβδ : p.β * (1 + η) * δ < p.μ * ε / 2) (hδε : δ ≤ ε / 4)
    (hIδ : ∀ τ, I τ ≤ δ) (hSup : ∀ τ, p.t₀ ≤ τ → S τ ≤ 1 + η) (h0 : 1 - S p.t₀ < δ) :
    ∀ τ, p.t₀ ≤ τ → 1 - S τ ≤ ε / 2 := by
  have hμ := p.μ_pos
  have hβ := p.β_pos
  have hα := p.α_nonneg
  obtain ⟨hsol, hSI, -⟩ := (p.isPositiveSolution_def G S E I R).1 h
  have hSpos : ∀ τ, 0 < S τ := fun τ => (hSI τ).1
  have hIpos : ∀ τ, 0 < I τ := fun τ => (hSI τ).2
  intro τ hτ
  have key := le_gronwallBound_of_liminf_deriv_right_le (f := fun σ => 1 - S σ)
    (f' := fun σ => -(p.B - p.β * S σ * p.force G I σ - p.μ * S σ +
      p.α * p.immunityReturn I σ))
    (δ := 1 - S p.t₀) (K := -p.μ) (ε := p.β * (1 + η) * δ) (a := p.t₀) (b := τ)
    (continuous_const.sub hsol.continuous_S).continuousOn
    (fun σ hσ _r hr => ((hsol.hasDerivWithinAt_S σ hσ.1).const_sub 1).liminf_right_slope_le hr)
    le_rfl (fun σ hσ => by
      show -(p.B - p.β * S σ * p.force G I σ - p.μ * S σ + p.α * p.immunityReturn I σ) ≤
        -p.μ * (1 - S σ) + p.β * (1 + η) * δ
      have hF := p.force_le G hG hIpos hδ.le (t := σ) fun s _ => hIδ _
      have hF0 := p.force_nonneg G hG hIpos σ
      have hR0 := p.immunityReturn_nonneg hIpos σ
      have hS1 := hSup σ hσ.1
      have hS0 := (hSpos σ).le
      rw [p.B_eq]
      have h1 : S σ * p.force G I σ ≤ (1 + η) * δ := mul_le_mul hS1 hF hF0 (by linarith)
      have h2 := mul_le_mul_of_nonneg_left h1 hβ.le
      have h3 := mul_nonneg hα hR0
      nlinarith) τ ⟨hτ, le_rfl⟩
  rw [gronwallBound_of_K_ne_0 (by linarith : -p.μ ≠ 0)] at key
  dsimp only at key
  have he := exp_pos (-p.μ * (τ - p.t₀))
  have he1 : exp (-p.μ * (τ - p.t₀)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  have hq : p.β * (1 + η) * δ / -p.μ * (exp (-p.μ * (τ - p.t₀)) - 1) =
      p.β * (1 + η) * δ / p.μ * (1 - exp (-p.μ * (τ - p.t₀))) := by
    field_simp
    ring
  rw [hq] at key
  have hb : p.β * (1 + η) * δ / p.μ < ε / 2 := by
    rw [div_lt_iff₀ hμ]
    linarith
  have hb0 : 0 ≤ p.β * (1 + η) * δ / p.μ := by positivity
  nlinarith

/-- **Lyapunov stability of the disease-free equilibrium.** Consider the vector-borne SEIRS model
with natural death rate $\mu > 0$, disease death rate $d \ge 0$, recovery rate $\alpha \ge 0$,
vector death rate $\mu_v \ge 0$, effective contact rate $\beta > 0$, initial time $t_0$ and
incubation periods $T_1$ in the vector and $T_2$ in the host, with constant-delay basic reproduction
number $R_0^\ast = \beta / (\mu + d + \alpha)$ and expected survival probability rate
$\mathbb E\big(e^{-(\mu_v T_1 + \mu T_2)}\big)$ of the parasite, and an incidence function $G$. If
either $R_0^\ast < 1$, or $R_0^\ast \ge 1$ and
$\mathbb E\big(e^{-(\mu_v T_1 + \mu T_2)}\big) < 1/R_0^\ast$, then the disease-free equilibrium
$(S, I) = (1, 0)$ is Lyapunov stable: for every $\varepsilon > 0$ there is $\delta > 0$ such that
every positive solution whose history satisfies $|S(t) - 1| < \delta$ and $I(t) < \delta$ for all
$t \le t_0$ satisfies $|S(t) - 1| < \varepsilon$ and $I(t) < \varepsilon$ for all $t \ge t_0$.

Stating it for the paths $t \mapsto (S(t_0 + t), I(t_0 + t))$ of positive solutions, with the
distance to $(1, 0)$ measured by the larger of $|S - 1|$ and $|I|$ over the whole history, is
introduced here.

Source: as stated on the repository page
[Extinction in a vector-borne SEIRS model with random delays](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/vector-borne-disease-models/vector-borne-seirs-model-with-random-delays/extinction-and-permanence-in-a-vector-borne-seirs-model-with-random-delays.md),
which credits [Divine Wanduku and B. O. Oluyede, *Some asymptotic properties of SEIRS models with
nonlinear incidence and random delays* (Theorem 4.1)][wanduku2020some] (not read; unverified). -/
theorem isLyapunovStable_diseaseFree (hG : IsIncidence G)
    (hR : p.basicReproductionNumber < 1 ∨
      (1 ≤ p.basicReproductionNumber ∧ p.expectedSurvival < 1 / p.basicReproductionNumber)) :
    MathlibExt.Dynamics.DelayEquilibriumStability.IsLyapunovStable
      (fun x : ℝ → ℝ × ℝ => ∃ S E I R, p.IsPositiveSolution G S E I R ∧
        ∀ t, x t = (S (t + p.t₀), I (t + p.t₀))) ((1 : ℝ), (0 : ℝ)) := by
  have hμ := p.μ_pos
  have hβ := p.β_pos
  have hα := p.α_nonneg
  have hd := p.d_nonneg
  have hneg := (p.survivalBound_le_decayRate (p.beta_mul_expectedSurvival_lt hR)).2
  set lam := p.decayRate / 2 with hlam_def
  have hlam : p.decayRate < lam := by linarith
  have hlam0 : lam < 0 := by linarith
  have hφ := p.charFun_neg_of_decayRate_lt hlam
  rw [charFun_def] at hφ
  set P := p.laplace₁ (p.μv + lam) * p.laplace₂ (p.μ + lam) with hP_def
  have hP : 0 ≤ P := mul_nonneg (p.laplace₁_nonneg _) (p.laplace₂_nonneg _)
  set φ := p.β * P - (p.μ + p.d + p.α) - lam with hφ_def
  set η₀ := -φ / (p.β * P + 1) with hη₀_def
  have hβP : 0 ≤ p.β * P := by positivity
  have hη₀ : 0 < η₀ := div_pos (by linarith) (by positivity)
  have hη₀P : p.β * (1 + η₀) * P - (p.μ + p.d + p.α) - lam < 0 := by
    have h1 : η₀ * (p.β * P + 1) = -φ := by
      rw [hη₀_def]
      field_simp
    nlinarith
  intro ε hε
  set η := min η₀ (ε / 2) with hη_def
  have hη : 0 < η := lt_min hη₀ (half_pos hε)
  have hηη₀ : η ≤ η₀ := min_le_left _ _
  have hηε : η ≤ ε / 2 := min_le_right _ _
  have hηP : p.β * (1 + η) * P - (p.μ + p.d + p.α) - lam < 0 := by
    have h1 : p.β * (1 + η) ≤ p.β * (1 + η₀) :=
      mul_le_mul_of_nonneg_left (by linarith) hβ.le
    have h2 : p.β * (1 + η) * P ≤ p.β * (1 + η₀) * P := mul_le_mul_of_nonneg_right h1 hP
    linarith
  set δ := min (min (η / 2) (p.μ * η / (2 * (p.α + 1))))
    (min (ε / 4) (p.μ * ε / (4 * (p.β * (1 + η) + 1)))) with hδ_def
  have hδ : 0 < δ :=
    lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
  have hδη : δ ≤ η / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδα : δ ≤ p.μ * η / (2 * (p.α + 1)) := (min_le_left _ _).trans (min_le_right _ _)
  have hδε : δ ≤ ε / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδβ : δ ≤ p.μ * ε / (4 * (p.β * (1 + η) + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hαδ : p.α * δ < p.μ * η := by
    have h1 : p.α * δ ≤ p.α * (p.μ * η / (2 * (p.α + 1))) := mul_le_mul_of_nonneg_left hδα hα
    have h2 : p.α * (p.μ * η / (2 * (p.α + 1))) < p.μ * η := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [mul_pos hμ hη]
    linarith
  have hβδ : p.β * (1 + η) * δ < p.μ * ε / 2 := by
    have h1 : p.β * (1 + η) * δ ≤ p.β * (1 + η) * (p.μ * ε / (4 * (p.β * (1 + η) + 1))) :=
      mul_le_mul_of_nonneg_left hδβ (by positivity)
    have h2 : p.β * (1 + η) * (p.μ * ε / (4 * (p.β * (1 + η) + 1))) < p.μ * ε / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hμ hε, mul_pos hβ hη]
    linarith
  refine ⟨δ, hδ, ?_⟩
  rintro x ⟨S, E, I, R, h, hx⟩ hhist t ht
  obtain ⟨hsol, hSI, -⟩ := (p.isPositiveSolution_def G S E I R).1 h
  have hSpos : ∀ τ, 0 < S τ := fun τ => (hSI τ).1
  have hIpos : ∀ τ, 0 < I τ := fun τ => (hSI τ).2
  have hhist' : ∀ τ, τ ≤ p.t₀ → |S τ - 1| < δ ∧ I τ < δ := by
    intro τ hτ
    have := hhist (τ - p.t₀) (by linarith)
    simp only [hx, sub_add_cancel, Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff] at this
    exact ⟨this.1, (le_abs_self _).trans_lt this.2⟩
  set M := δ * exp (-(lam * p.t₀)) with hM_def
  have hM0 : 0 < M := by positivity
  have hMexp : ∀ τ, M * exp (lam * τ) = δ * exp (lam * (τ - p.t₀)) := by
    intro τ
    rw [hM_def, mul_assoc, ← exp_add]
    congr 2
    ring
  have hMle : ∀ τ, p.t₀ ≤ τ → M * exp (lam * τ) ≤ δ := by
    intro τ hτ
    rw [hMexp]
    have : exp (lam * (τ - p.t₀)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
    nlinarith
  have hMge : ∀ τ, τ ≤ p.t₀ → δ ≤ M * exp (lam * τ) := by
    intro τ hτ
    rw [hMexp]
    have : 1 ≤ exp (lam * (τ - p.t₀)) := one_le_exp (by nlinarith)
    nlinarith
  have hbar := p.stability_barrier G hG h hlam0 hδ hηP hαδ hδη hhist'
  have hIδ : ∀ τ, I τ ≤ δ := by
    intro τ
    rcases le_or_gt τ p.t₀ with h1 | h1
    · exact (hhist' τ h1).2.le
    · exact (hbar τ h1.le).1.trans (hMle τ h1.le)
  have hSup : ∀ τ, p.t₀ ≤ τ → S τ ≤ 1 + η := fun τ hτ => (hbar τ hτ).2
  have h0 : 1 - S p.t₀ < δ := by
    have h1 := (hhist' p.t₀ le_rfl).1
    have h2 := neg_abs_le (S p.t₀ - 1)
    linarith
  have hSlo := p.stability_lower G hG h hδ hη hβδ hδε hIδ hSup h0
  have hτ : p.t₀ ≤ t + p.t₀ := by linarith
  simp only [hx, Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
  refine ⟨abs_lt.2 ⟨?_, ?_⟩, ?_⟩
  · have := hSlo _ hτ
    linarith
  · have := hSup _ hτ
    linarith
  · rw [abs_of_pos (hIpos _)]
    have := hIδ (t + p.t₀)
    linarith

end Parameters

end Domains.Biology.Epidemiology.VectorBorneSEIRS
