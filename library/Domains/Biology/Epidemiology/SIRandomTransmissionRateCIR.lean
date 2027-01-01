/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SIRandomTransmissionRate
public import Domains.Biology.CancerGenomics.BiomarkerSheddingSDE
public import MathlibExt.Probability.ItoIntegral
import MathlibExt.Probability.ItoDensity
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The integrated intensity of a Cox–Ingersoll–Ross transmission rate

For the SI epidemic with a random transmission rate of
`Domains.Biology.Epidemiology.SIRandomTransmissionRate`, with no intervention and a
Cox–Ingersoll–Ross rate `dP = κ(η - P) dt + σ √P dW`, given as a solution in the form
`Domains.Biology.CancerGenomics.BiomarkerSheddingSDE.IsSolutionFrom`, this file gives the mean of
the integrated intensity `H t = ∫₀ᵗ P`. With the parameters bundled in `CIRParams`, it defines on
the page's domain `0 < λ < λc = κ² / (2 σ²)`, `t ≥ 0` the coefficients `CIRParams.A` and
`CIRParams.B` of the Laplace transform of `H t`, the cumulant function `CIRParams.cumulant`, its
derivative `CIRParams.cumulantSlope` in `λ` and the Chernoff exponent `CIRParams.chernoffExponent`.

Below, `expected_intensity_cir` takes `κ > 0` and `t ≥ 0`, with `η`, `σ` and `p₀` any reals;
`CIRParams.riccati` takes `κ, σ > 0`, `0 < λ < λc` and `t ≥ 0`; and `CIRParams.chernoff_minimizer`
takes `κ, η, σ > 0`, `p₀ ≥ 0` and `t > 0`. The positivity of `κ` and `σ` is part of `CIRParams`,
which does not require `η > 0`; `CIRParams.chernoff_minimizer` assumes it.

## Main results

* `expected_intensity_cir`: `E[H t] = ∫₀ᵗ (η + (p₀ - η) e^{-κ s}) ds` for every nonnegative
  solution started at `p₀`.
* `CIRParams.riccati`: `A` and `B` solve `∂ₜB = σ² B² / 2 - κ B + λ`, `∂ₜA = κ η B`,
  `A(0, λ) = B(0, λ) = 0`.
* `CIRParams.tendsto_slope_cumulant`: `CIRParams.cumulantSlope` is the derivative of the cumulant
  function in `λ`.
* `CIRParams.chernoff_minimizer`: the exponent `-λ M + Λ_t(λ)` is strictly convex on `(0, λc)`;
  when `E[H t] < M < Λ_t'(λc-)` it has a unique minimizer, the root of `∂_λ Λ_t(λ) = M`, which
  increases strictly with `M`; and when `M ≥ Λ_t'(λc-)` it decreases strictly on `(0, λc)` and has
  no minimizer there.
-/

public section

namespace Domains.Biology.Epidemiology.SIRandomTransmissionRate

open Set Filter Topology Real MeasureTheory
open scoped NNReal ENNReal

-- The total formula for `B(t, λ)`, used for the calculus; `CIRParams.B` is its restriction to
-- the page's domain.
private noncomputable def cirBFun (κ σ l t : ℝ) : ℝ :=
  2 * l * (exp (√(κ ^ 2 - 2 * σ ^ 2 * l) * t) - 1) /
    ((√(κ ^ 2 - 2 * σ ^ 2 * l) + κ) * (exp (√(κ ^ 2 - 2 * σ ^ 2 * l) * t) - 1) +
      2 * √(κ ^ 2 - 2 * σ ^ 2 * l))

-- The total formula for `A(t, λ)`; `CIRParams.A` is its restriction to the page's domain.
private noncomputable def cirAFun (κ η σ l t : ℝ) : ℝ :=
  2 * κ * η / σ ^ 2 * log (2 * √(κ ^ 2 - 2 * σ ^ 2 * l) *
      exp ((√(κ ^ 2 - 2 * σ ^ 2 * l) + κ) * t / 2) /
    ((√(κ ^ 2 - 2 * σ ^ 2 * l) + κ) * (exp (√(κ ^ 2 - 2 * σ ^ 2 * l) * t) - 1) +
      2 * √(κ ^ 2 - 2 * σ ^ 2 * l)))

-- The Riccati system for the total formulas, at every `t ≥ 0`, for `0 < λ < λc`.
private theorem riccati_fun {κ η σ l : ℝ} (hκ : 0 < κ) (hσ : 0 < σ) (hl : 0 < l)
    (hlc : l < κ ^ 2 / (2 * σ ^ 2)) :
    cirBFun κ σ l 0 = 0 ∧ cirAFun κ η σ l 0 = 0 ∧ ∀ t, 0 ≤ t →
      HasDerivAt (cirBFun κ σ l) (σ ^ 2 / 2 * cirBFun κ σ l t ^ 2 - κ * cirBFun κ σ l t + l) t ∧
      HasDerivAt (cirAFun κ η σ l) (κ * η * cirBFun κ σ l t) t := by
  set γ := √(κ ^ 2 - 2 * σ ^ 2 * l) with hγdef
  have hdisc : 0 < κ ^ 2 - 2 * σ ^ 2 * l := by
    rw [lt_div_iff₀ (by positivity)] at hlc; linarith
  have hγ : 0 < γ := Real.sqrt_pos.2 hdisc
  have hγ2 : γ ^ 2 = κ ^ 2 - 2 * σ ^ 2 * l := Real.sq_sqrt hdisc.le
  have hσ2 : σ ^ 2 = (κ ^ 2 - γ ^ 2) / (2 * l) := by
    rw [hγ2]; field_simp; ring
  have hkg : 0 < κ ^ 2 - γ ^ 2 := by
    rw [hγ2]; have := mul_pos (pow_pos hσ 2) hl; linarith
  set D : ℝ → ℝ := fun t => (γ + κ) * (exp (γ * t) - 1) + 2 * γ with hDdef
  have hDpos : ∀ t, 0 ≤ t → 0 < D t := fun t ht => by
    have : 0 ≤ exp (γ * t) - 1 := by
      have := add_one_le_exp (γ * t); nlinarith [mul_nonneg hγ.le ht]
    simp only [hDdef]; positivity
  refine ⟨?_, ?_, fun t ht => ⟨?_, ?_⟩⟩
  · simp [cirBFun]
  · simp only [cirAFun, ← hγdef, mul_zero, zero_div, exp_zero, sub_self, zero_add, mul_one]
    rw [div_self (by positivity), log_one, mul_zero]
  · have hE : HasDerivAt (fun t => exp (γ * t)) (exp (γ * t) * γ) t := by
      simpa using ((hasDerivAt_id t).const_mul γ).exp
    have hN : HasDerivAt (fun t => 2 * l * (exp (γ * t) - 1)) (2 * l * (exp (γ * t) * γ)) t :=
      (hE.sub_const 1).const_mul _
    have hD : HasDerivAt D ((γ + κ) * (exp (γ * t) * γ)) t := by
      simpa [hDdef] using ((hE.sub_const 1).const_mul (γ + κ)).add_const (2 * γ)
    have hDt := hDpos t ht
    refine (hN.div hD hDt.ne').congr_deriv ?_
    simp only [cirBFun, ← hγdef]
    change _ = σ ^ 2 / 2 * (2 * l * (exp (γ * t) - 1) / D t) ^ 2 -
      κ * (2 * l * (exp (γ * t) - 1) / D t) + l
    rw [hσ2]
    simp only [hDdef] at hDt ⊢
    field_simp
    ring
  · have hE : HasDerivAt (fun t => exp (γ * t)) (exp (γ * t) * γ) t := by
      simpa using ((hasDerivAt_id t).const_mul γ).exp
    have hE2 : HasDerivAt (fun t => exp ((γ + κ) * t / 2))
        (exp ((γ + κ) * t / 2) * ((γ + κ) / 2)) t := by
      have := (((hasDerivAt_id t).const_mul (γ + κ)).div_const 2).exp
      simpa [mul_div_assoc] using this
    have hD : HasDerivAt D ((γ + κ) * (exp (γ * t) * γ)) t := by
      simpa [hDdef] using ((hE.sub_const 1).const_mul (γ + κ)).add_const (2 * γ)
    have hDt := hDpos t ht
    have hg := (hE2.const_mul (2 * γ)).div hD hDt.ne'
    have hgpos : 0 < 2 * γ * exp ((γ + κ) * t / 2) / D t := by positivity
    have hlog := (hg.log hgpos.ne').const_mul (2 * κ * η / σ ^ 2)
    refine hlog.congr_deriv ?_
    simp only [cirBFun, ← hγdef, Pi.div_apply]
    change _ = κ * η * (2 * l * (exp (γ * t) - 1) / D t)
    rw [hσ2]
    simp only [hDdef] at hDt ⊢
    have he1 := exp_pos (γ * t)
    have he2 := exp_pos ((γ + κ) * t / 2)
    field_simp
    ring

/-! ### The expected integrated intensity -/

-- The integral of the mean `η + (p₀ - η) e^{-κ s}` of the CIR rate over `[0, u]`.
private theorem integral_cirMean {κ η p₀ : ℝ} (hκ : κ ≠ 0) (u : ℝ) :
    ∫ s in (0 : ℝ)..u, (η + (p₀ - η) * exp (-κ * s)) =
      η * u + (p₀ - η) * (1 - exp (-κ * u)) / κ := by
  have hder : ∀ s ∈ uIcc (0 : ℝ) u, HasDerivAt (fun s => η * s - (p₀ - η) * exp (-κ * s) / κ)
      (η + (p₀ - η) * exp (-κ * s)) s := by
    intro s _
    have he : HasDerivAt (fun s => exp (-κ * s)) (exp (-κ * s) * (-κ)) s := by
      simpa using ((hasDerivAt_id s).const_mul (-κ)).exp
    have := ((hasDerivAt_id s).const_mul η).sub ((he.const_mul (p₀ - η)).div_const κ)
    refine this.congr_deriv ?_
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (by
    refine (Continuous.intervalIntegrable ?_ _ _)
    exact continuous_const.add (continuous_const.mul (continuous_exp.comp
      (continuous_const.mul continuous_id))))]
  simp only [mul_zero, exp_zero]
  field_simp
  ring

-- A locally integrable `d` with `d t = -κ ∫₀ᵗ d` on `[0, ∞)` vanishes there: the primitive
-- `F` is continuous, so `d = -κ F` is continuous, `F' = -κ F` and `F 0 = 0`, and Grönwall gives
-- `F = 0`.
private theorem eq_zero_of_volterra {d : ℝ → ℝ} {κ : ℝ}
    (hint : ∀ t, 0 ≤ t → IntervalIntegrable d volume 0 t)
    (heq : ∀ t, 0 ≤ t → d t = -κ * ∫ s in (0 : ℝ)..t, d s) : ∀ t, 0 ≤ t → d t = 0 := by
  set G : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, d s
  have hGc : ContinuousOn G (Ici 0) := continuousOn_primitive_Ici hint
  have hdc : ContinuousOn d (Ici 0) :=
    (hGc.const_smul (-κ)).congr fun t ht => heq t ht
  intro t ht
  have hG0 : ∀ u ∈ Icc (0 : ℝ) t, G u = 0 :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := |κ|)
      (hGc.mono Icc_subset_Ici_self)
      (fun u hu => intervalIntegral.integral_hasDerivWithinAt_right (t := Ioi u)
        ((hdc.mono fun x hx => by
          rw [uIcc_of_le hu.1] at hx; exact hx.1).intervalIntegrable)
        ((hdc.mono fun x hx => hu.1.trans (le_of_lt hx)).stronglyMeasurableAtFilter_nhdsWithin
          measurableSet_Ioi u)
        ((hdc u hu.1).mono fun x hx => hu.1.trans (le_of_lt hx)))
      (by simp [G])
      (fun u hu => by
        rw [heq u hu.1, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_neg])
  rw [heq t ht]
  change -κ * G t = 0
  rw [hG0 t ⟨ht, le_rfl⟩, mul_zero]

open ProbabilityTheory in
open Domains.Biology.CancerGenomics.BiomarkerSheddingSDE (IsSolutionFrom) in
/-- **Mean of the integrated CIR intensity.** With $\varphi \equiv 1$ (no intervention), so that
$H_t = \int_0^t P_s\,ds$, and the Cox–Ingersoll–Ross process
$dP_t = \kappa(\eta - P_t)\,dt + \sigma\sqrt{P_t}\,dW_t$,
$\mathbb E[H_t] = \int_0^t [\eta + (p_0 - \eta)e^{-\kappa s}]\,ds$.

The following readings are introduced here. The Cox–Ingersoll–Ross process is a nonnegative
solution with continuous paths, started at the deterministic value $p_0$, of the integral form of
its equation driven by a Brownian motion adapted to the filtration with increments independent of
the past, with the square root read as the real square root. The statement is made for
$\kappa > 0$, every real $\eta$, $\sigma$ and $p_0$, and every time $t \ge 0$.

Source: as stated on the repository page
[Asymptotic susceptible fraction under CIR and Jacobi transmission rates](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/stochastic-epidemic-models/stochastic-differential-equation-models/stochastic-differential-epidemic-models/si-epidemics-with-stochastic-transmission-rate/asymptotic-susceptible-fraction-under-cir-and-jacobi-transmission-rates.md),
which credits L. A. Valencia, R. A. Morán-Vásquez and D. H. Cataño Salazar, [*Modeling
transmission intensity in SI epidemics via CIR and Jacobi processes: Asymptotic results and
preliminary intervention strategies*, Mathematical Biosciences and Engineering 23 (2026),
1995–2017][valencia2026modeling], with locators from its preprint version, arXiv:2604.02224 (2026)
(Proposition 2.1, Theorems 2.2–2.3, Lemmas 2.4–2.5, Propositions 2.6–2.7, Corollary 2.8,
Proposition 2.9) (not read; unverified). -/
theorem expected_intensity_cir {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W μ)
    (hWF : Adapted F W)
    (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance)
      (F s) μ)
    {κ η σ p₀ : ℝ} (hκ : 0 < κ) {P : ℝ≥0 → Ω → ℝ}
    (hP : IsSolutionFrom μ F W (fun _ => κ * η) κ (fun y => σ * √y) 0 p₀ P)
    (hnn : ∀ᵐ ω ∂μ, ∀ t, 0 ≤ P t ω) (t : ℝ) (ht : 0 ≤ t) :
    ∫ ω, (∫ s in (0 : ℝ)..t, P s.toNNReal ω) ∂μ =
      ∫ s in (0 : ℝ)..t, (η + (p₀ - η) * exp (-κ * s)) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  obtain ⟨hprog, hcont, happrox, -, heq⟩ := hP
  set I := itoIntegral μ F W (fun s ω => σ * √(P s ω)) with hIdef
  have hmart : Martingale I F μ := martingale_itoIntegral hW hWF hInd happrox
  have hImean : ∀ u, ∫ ω, I u ω ∂μ = ∫ ω, I 0 ω ∂μ := fun u => by
    rw [← integral_condExp (F.le 0) (f := I u)]
    exact integral_congr_ae (hmart.condExp_ae_eq zero_le)
  have hjm : Measurable fun p : ℝ × Ω => P p.1.toNNReal p.2 :=
    ProbabilityTheory.IsProgressive.measurable_toNNReal hprog
  have hpath : ∀ᵐ ω ∂μ, ∀ u v : ℝ, IntervalIntegrable (fun s => P s.toNNReal ω) volume u v :=
    hcont.mono fun ω h u v => (h.comp continuous_real_toNNReal).intervalIntegrable u v
  -- the pathwise intensity and its measurability
  set Hp : ℝ → Ω → ℝ := fun u ω => ∫ s in (0 : ℝ)..u, P s.toNNReal ω with hHpdef
  have hHpm : ∀ u, 0 ≤ u → AEStronglyMeasurable (Hp u) μ := by
    intro u hu
    have hsm : StronglyMeasurable fun p : Ω × ℝ => P p.2.toNNReal p.1 :=
      (hjm.comp measurable_swap).stronglyMeasurable
    have h := hsm.integral_prod_right' (ν := volume.restrict (Ioc 0 u))
    refine h.aestronglyMeasurable.congr (Eventually.of_forall fun ω => ?_)
    simp only [hHpdef, intervalIntegral.integral_of_le hu]
  -- the integral equation, rearranged, at each time `u`
  have hkey : ∀ u : ℝ, 0 ≤ u → ∀ᵐ ω ∂μ, κ * Hp u ω =
      p₀ + κ * η * u + (I u.toNNReal ω - I 0 ω) - P u.toNNReal ω := by
    intro u hu
    filter_upwards [heq u.toNNReal zero_le, hpath] with ω hω hpω
    have hI : ∫ v in (0 : ℝ)..(u.toNNReal : ℝ), (κ * η - κ * P v.toNNReal ω) =
        κ * η * u - κ * Hp u ω := by
      rw [Real.coe_toNNReal _ hu, intervalIntegral.integral_sub intervalIntegrable_const
        ((hpω 0 u).const_mul κ), intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, smul_eq_mul, sub_zero]
      ring
    simp only [NNReal.coe_zero] at hω
    rw [hI] at hω
    linarith
  -- integrability of the intensity and of the rate at each time
  have hHpint : ∀ u, 0 ≤ u → Integrable (Hp u) μ := by
    intro u hu
    have hbd : Integrable (fun ω => (p₀ + κ * η * u + (I u.toNNReal ω - I 0 ω)) / κ) μ :=
      ((integrable_const _).add ((hmart.integrable _).sub (hmart.integrable 0))).div_const κ
    refine hbd.mono' (hHpm u hu) ?_
    filter_upwards [hkey u hu, hnn, hpath] with ω hω hnω hpω
    have h0 : 0 ≤ Hp u ω :=
      intervalIntegral.integral_nonneg hu fun s _ => hnω _
    rw [Real.norm_eq_abs, abs_of_nonneg h0, le_div_iff₀ hκ, mul_comm]
    linarith [hnω u.toNNReal]
  have hPint : ∀ u : ℝ, 0 ≤ u → Integrable (P u.toNNReal) μ := by
    intro u hu
    have h : Integrable (fun ω => p₀ + κ * η * u + (I u.toNNReal ω - I 0 ω) - κ * Hp u ω) μ :=
      ((integrable_const _).add ((hmart.integrable _).sub (hmart.integrable 0))).sub
        ((hHpint u hu).const_mul κ)
    refine h.congr ?_
    filter_upwards [hkey u hu] with ω hω
    linarith
  -- the mean `m`, and the swap of the time integral with the expectation
  set m : ℝ → ℝ := fun s => ∫ ω, P s.toNNReal ω ∂μ with hmdef
  have hprod : ∀ u, 0 ≤ u → Integrable (Function.uncurry fun ω (s : ℝ) => P s.toNNReal ω)
      (μ.prod (volume.restrict (Ioc 0 u))) := by
    intro u hu
    have hsm : AEStronglyMeasurable (Function.uncurry fun ω (s : ℝ) => P s.toNNReal ω)
        (μ.prod (volume.restrict (Ioc 0 u))) :=
      (hjm.comp measurable_swap).aestronglyMeasurable
    refine (integrable_prod_iff hsm).2 ⟨?_, ?_⟩
    · filter_upwards [hpath] with ω hpω
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hu).1 (hpω 0 u)
    · refine (hHpint u hu).congr ?_
      filter_upwards [hnn] with ω hnω
      simp only [hHpdef, Function.uncurry_apply_pair, intervalIntegral.integral_of_le hu,
        Real.norm_eq_abs]
      exact integral_congr_ae (Eventually.of_forall fun s => (abs_of_nonneg (hnω _)).symm)
  have hswap : ∀ u, 0 ≤ u → ∫ ω, Hp u ω ∂μ = ∫ s in (0 : ℝ)..u, m s := by
    intro u hu
    have h := integral_integral_swap (hprod u hu)
    simp only [hHpdef, hmdef, intervalIntegral.integral_of_le hu]
    exact h
  have hmint : ∀ u, 0 ≤ u → IntervalIntegrable m volume 0 u := fun u hu =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hu).2 (hprod u hu).integral_prod_right
  have hmeq : ∀ u, 0 ≤ u → m u = p₀ + κ * η * u - κ * ∫ s in (0 : ℝ)..u, m s := by
    intro u hu
    have h := integral_congr_ae (hkey u hu)
    rw [integral_const_mul, integral_sub, integral_add (integrable_const _),
      integral_sub (hmart.integrable _) (hmart.integrable 0), hImean, sub_self, integral_const,
      probReal_univ, one_smul, add_zero, hswap u hu] at h
    · simp only [hmdef]
      linarith
    · exact (hmart.integrable _).sub (hmart.integrable 0)
    · exact (integrable_const _).add ((hmart.integrable _).sub (hmart.integrable 0))
    · exact hPint u hu
  -- the closed form solves the same equation
  set m' : ℝ → ℝ := fun s => η + (p₀ - η) * exp (-κ * s) with hm'def
  have hm'int : ∀ u, ∫ s in (0 : ℝ)..u, m' s = η * u + (p₀ - η) * (1 - exp (-κ * u)) / κ :=
    integral_cirMean hκ.ne'
  have hm'eq : ∀ u, m' u = p₀ + κ * η * u - κ * ∫ s in (0 : ℝ)..u, m' s := by
    intro u
    rw [hm'int u]
    simp only [hm'def]
    field_simp
    ring
  have hm'ii : ∀ u, IntervalIntegrable m' volume 0 u := fun u =>
    (continuous_const.add (continuous_const.mul (continuous_exp.comp
      (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  -- uniqueness for the linear Volterra equation
  have hd := eq_zero_of_volterra (d := fun s => m s - m' s) (κ := κ)
    (fun u hu => (hmint u hu).sub (hm'ii u))
    (fun u hu => by
      rw [intervalIntegral.integral_sub (hmint u hu) (hm'ii u), hmeq u hu, hm'eq u]
      ring)
  rw [hswap t ht]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht] at hs
  have := hd s hs.1
  simp only [hm'def] at this
  linarith

/-! ### Strict convexity of the Chernoff exponent -/

-- If `w' = a w + b` on `[0, t]` with `a` continuous, `b > 0` on `(0, t)` and `w 0 = 0`, then
-- `w t > 0`: the product of `w` with the integrating factor `exp (-∫₀ˢ a)` has derivative
-- `exp (-∫₀ˢ a) b > 0`.
private theorem pos_of_linear {w a b : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hw : ∀ s ∈ Icc 0 t, HasDerivAt w (a s * w s + b s) s) (ha : ContinuousOn a (Icc 0 t))
    (hb : ∀ s ∈ Ioo 0 t, 0 < b s) (h0 : w 0 = 0) : 0 < w t := by
  set G : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, a r
  set g : ℝ → ℝ := fun s => exp (-G s) * w s
  have hGc : ContinuousOn G (Icc 0 t) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      ((ha.mono (uIcc_of_le ht.le).subset).integrableOn_compact isCompact_uIcc)
    rwa [uIcc_of_le ht.le] at this
  have hwc : ContinuousOn w (Icc 0 t) := fun s hs => (hw s hs).continuousAt.continuousWithinAt
  have hgc : ContinuousOn g (Icc 0 t) := (continuous_exp.comp_continuousOn hGc.neg).mul hwc
  have hGd : ∀ s ∈ Ioo 0 t, HasDerivAt G (a s) s := fun s hs =>
    intervalIntegral.integral_hasDerivAt_right
      ((ha.mono fun x hx => by
        rw [uIcc_of_le hs.1.le] at hx; exact ⟨hx.1, hx.2.trans hs.2.le⟩).intervalIntegrable)
      ((ha.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
      (ha.continuousAt (Icc_mem_nhds hs.1 hs.2))
  have hgd : ∀ s ∈ Ioo 0 t, HasDerivAt g (exp (-G s) * b s) s := by
    intro s hs
    have h2 := ((hGd s hs).neg.exp).mul (hw s (Ioo_subset_Icc_self hs))
    refine h2.congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  have hmono : StrictMonoOn g (Icc 0 t) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 t) hgc fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(hgd s hs).deriv]
    exact mul_pos (exp_pos _) (hb s hs)
  have h := hmono ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht
  simp only [g, h0, mul_zero] at h
  exact pos_of_mul_pos_right h (exp_pos _).le

-- `B(s, λ)` increases strictly in `λ` for `s > 0`: the difference solves a linear equation with
-- forcing `λ₂ - λ₁ > 0`.
private theorem cirB_lt_cirB {κ σ l₁ l₂ s : ℝ} (hκ : 0 < κ) (hσ : 0 < σ) (h1 : 0 < l₁)
    (h12 : l₁ < l₂) (h2 : l₂ < κ ^ 2 / (2 * σ ^ 2)) (hs : 0 < s) :
    cirBFun κ σ l₁ s < cirBFun κ σ l₂ s := by
  obtain ⟨hB1, -, hd1⟩ := riccati_fun (η := 0) hκ hσ h1 (h12.trans h2)
  obtain ⟨hB2, -, hd2⟩ := riccati_fun (η := 0) hκ hσ (h1.trans h12) h2
  have hc2 : ContinuousOn (cirBFun κ σ l₂) (Icc 0 s) := fun r hr =>
    (hd2 r hr.1).1.continuousAt.continuousWithinAt
  have hc1 : ContinuousOn (cirBFun κ σ l₁) (Icc 0 s) := fun r hr =>
    (hd1 r hr.1).1.continuousAt.continuousWithinAt
  have h := pos_of_linear (w := fun r => cirBFun κ σ l₂ r - cirBFun κ σ l₁ r)
    (a := fun r => σ ^ 2 / 2 * (cirBFun κ σ l₂ r + cirBFun κ σ l₁ r) - κ) (b := fun _ => l₂ - l₁) hs
    (fun r hr => ((hd2 r hr.1).1.sub (hd1 r hr.1).1).congr_deriv (by ring))
    ((continuousOn_const.mul (hc2.add hc1)).sub continuousOn_const)
    (fun _ _ => sub_pos.2 h12) (by simp [hB1, hB2])
  linarith

-- Strict convexity of `λ ↦ B(s, λ)` for `s > 0` (the Riccati comparison): the gap `w` between
-- the chord and the curve solves `w' = a w + (σ² / 2) α β (B(s, x) - B(s, y))²`.
private theorem cirB_lt_chord {κ σ x y α β s : ℝ} (hκ : 0 < κ) (hσ : 0 < σ)
    (hx : x ∈ Ioo 0 (κ ^ 2 / (2 * σ ^ 2))) (hy : y ∈ Ioo 0 (κ ^ 2 / (2 * σ ^ 2))) (hxy : x ≠ y)
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β = 1) (hs : 0 < s) :
    cirBFun κ σ (α * x + β * y) s < α * cirBFun κ σ x s + β * cirBFun κ σ y s := by
  have hθ : α * x + β * y ∈ Ioo 0 (κ ^ 2 / (2 * σ ^ 2)) :=
    (convex_Ioo _ _) hx hy hα.le hβ.le hαβ
  obtain ⟨hBx, -, hdx⟩ := riccati_fun (η := 0) hκ hσ hx.1 hx.2
  obtain ⟨hBy, -, hdy⟩ := riccati_fun (η := 0) hκ hσ hy.1 hy.2
  obtain ⟨hBθ, -, hdθ⟩ := riccati_fun (η := 0) hκ hσ hθ.1 hθ.2
  have hc : ∀ l ∈ Ioo 0 (κ ^ 2 / (2 * σ ^ 2)), ContinuousOn (cirBFun κ σ l) (Icc 0 s) :=
    fun l hl r hr =>
      ((riccati_fun (η := 0) hκ hσ hl.1 hl.2).2.2 r hr.1).1.continuousAt.continuousWithinAt
  have h := pos_of_linear
    (w := fun r => α * cirBFun κ σ x r + β * cirBFun κ σ y r - cirBFun κ σ (α * x + β * y) r)
    (a := fun r => σ ^ 2 / 2 * (α * cirBFun κ σ x r + β * cirBFun κ σ y r +
      cirBFun κ σ (α * x + β * y) r) - κ)
    (b := fun r => σ ^ 2 / 2 * α * β * (cirBFun κ σ x r - cirBFun κ σ y r) ^ 2) hs
    (fun r hr => ((((hdx r hr.1).1.const_mul α).add ((hdy r hr.1).1.const_mul β)).sub
      (hdθ r hr.1).1).congr_deriv (by
        linear_combination (-(σ ^ 2 / 2) * (α * cirBFun κ σ x r ^ 2 + β * cirBFun κ σ y r ^ 2) -
          0) * hαβ))
    (((continuousOn_const.mul ((((hc x hx).const_smul α).add ((hc y hy).const_smul β)).add
      (hc _ hθ))).sub continuousOn_const))
    (fun r hr => by
      have hne : cirBFun κ σ x r - cirBFun κ σ y r ≠ 0 := by
        rcases lt_or_gt_of_ne hxy with h | h
        · exact sub_ne_zero.2 (cirB_lt_cirB hκ hσ hx.1 h hy.2 hr.1).ne
        · exact sub_ne_zero.2 (cirB_lt_cirB hκ hσ hy.1 h hx.2 hr.1).ne'
      positivity)
    (by simp [hBx, hBy, hBθ])
  linarith

-- `A(t, λ) = κ η ∫₀ᵗ B(s, λ) ds`, from `∂ₜA = κ η B` and `A(0, λ) = 0`.
private theorem cirA_eq_integral {κ η σ l t : ℝ} (hκ : 0 < κ) (hσ : 0 < σ)
    (hl : l ∈ Ioo 0 (κ ^ 2 / (2 * σ ^ 2))) (ht : 0 ≤ t) :
    cirAFun κ η σ l t = κ * η * ∫ s in (0 : ℝ)..t, cirBFun κ σ l s := by
  obtain ⟨-, hA0, hd⟩ := riccati_fun (η := η) hκ hσ hl.1 hl.2
  have hcB : ContinuousOn (cirBFun κ σ l) (uIcc 0 t) := fun r hr => by
    rw [uIcc_of_le ht] at hr
    exact (hd r hr.1).1.continuousAt.continuousWithinAt
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr => (hd r (by rw [uIcc_of_le ht] at hr; exact hr.1)).2)
    ((hcB.const_smul (κ * η)).intervalIntegrable), hA0, sub_zero]

-- Strict convexity of `λ ↦ A(t, λ) + B(t, λ) p₀` on `(0, λc)` for `t > 0`: `A` is `κ η` times
-- the integral of `B` over `[0, t]`, and `B(s, ·)` is strictly convex for every `s > 0`.
private theorem strictConvexOn_cirExponent {κ η σ p₀ t : ℝ} (hκ : 0 < κ) (hη : 0 < η) (hσ : 0 < σ)
    (hp₀ : 0 ≤ p₀) (ht : 0 < t) :
    StrictConvexOn ℝ (Ioo 0 (κ ^ 2 / (2 * σ ^ 2)))
      (fun l => cirAFun κ η σ l t + cirBFun κ σ l t * p₀) := by
  refine ⟨convex_Ioo _ _, fun x hx y hy hxy α β hα hβ hαβ => ?_⟩
  have hθ : α • x + β • y ∈ Ioo 0 (κ ^ 2 / (2 * σ ^ 2)) :=
    (convex_Ioo _ _) hx hy hα.le hβ.le hαβ
  simp only [smul_eq_mul] at hθ ⊢
  have hc : ∀ l ∈ Ioo 0 (κ ^ 2 / (2 * σ ^ 2)), ContinuousOn (cirBFun κ σ l) (Icc 0 t) :=
    fun l hl r hr =>
      ((riccati_fun (η := 0) hκ hσ hl.1 hl.2).2.2 r hr.1).1.continuousAt.continuousWithinAt
  have hint : ∫ s in (0 : ℝ)..t, cirBFun κ σ (α * x + β * y) s <
      ∫ s in (0 : ℝ)..t, (α * cirBFun κ σ x s + β * cirBFun κ σ y s) :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt ht (hc _ hθ)
      (((hc x hx).const_smul α).add ((hc y hy).const_smul β))
      (fun s hs => (cirB_lt_chord hκ hσ hx hy hxy hα hβ hαβ hs.1).le)
      ⟨t, ⟨ht.le, le_rfl⟩, cirB_lt_chord hκ hσ hx hy hxy hα hβ hαβ ht⟩
  have hsplit : ∫ s in (0 : ℝ)..t, (α * cirBFun κ σ x s + β * cirBFun κ σ y s) =
      (α * ∫ s in (0 : ℝ)..t, cirBFun κ σ x s) + β * ∫ s in (0 : ℝ)..t, cirBFun κ σ y s := by
    have hxi : IntervalIntegrable (fun s => α * cirBFun κ σ x s) volume 0 t :=
      (continuousOn_const.mul ((hc x hx).mono (uIcc_of_le ht.le).subset)).intervalIntegrable
    have hyi : IntervalIntegrable (fun s => β * cirBFun κ σ y s) volume 0 t :=
      (continuousOn_const.mul ((hc y hy).mono (uIcc_of_le ht.le).subset)).intervalIntegrable
    rw [intervalIntegral.integral_add hxi hyi, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hB := cirB_lt_chord hκ hσ hx hy hxy hα hβ hαβ ht
  rw [cirA_eq_integral hκ hσ hθ ht.le, cirA_eq_integral hκ hσ hx ht.le,
    cirA_eq_integral hκ hσ hy ht.le]
  have hκη : 0 < κ * η := mul_pos hκ hη
  have h1 := mul_lt_mul_of_pos_left hint hκη
  rw [hsplit] at h1
  have h2 := mul_le_mul_of_nonneg_right hB.le hp₀
  calc _ < κ * η * ((α * ∫ s in (0 : ℝ)..t, cirBFun κ σ x s) +
        β * ∫ s in (0 : ℝ)..t, cirBFun κ σ y s) +
          (α * cirBFun κ σ x t + β * cirBFun κ σ y t) * p₀ :=
        add_lt_add_of_lt_of_le h1 h2
    _ = _ := by ring

/-! ### The minimizer of the Chernoff exponent -/

-- The total formula for `Λ_t(λ) = A(t, λ) + B(t, λ) p₀`.
private noncomputable def cirCumulantFun (κ η σ p₀ t l : ℝ) : ℝ :=
  cirAFun κ η σ l t + cirBFun κ σ l t * p₀

-- The cumulant function is differentiable in `λ` on `(-∞, λc)`.
private theorem differentiableAt_cirCumulant {κ η σ p₀ t l : ℝ} (hκ : 0 < κ) (hσ : 0 < σ)
    (ht : 0 ≤ t) (hl : l < κ ^ 2 / (2 * σ ^ 2)) :
    DifferentiableAt ℝ (cirCumulantFun κ η σ p₀ t) l := by
  have hdisc : 0 < κ ^ 2 - 2 * σ ^ 2 * l := by
    rw [lt_div_iff₀ (by positivity)] at hl; linarith
  have hγ : 0 < √(κ ^ 2 - 2 * σ ^ 2 * l) := Real.sqrt_pos.2 hdisc
  have he : 0 ≤ exp (√(κ ^ 2 - 2 * σ ^ 2 * l) * t) - 1 := by
    have := add_one_le_exp (√(κ ^ 2 - 2 * σ ^ 2 * l) * t)
    nlinarith [mul_nonneg hγ.le ht]
  have h1 : κ ^ 2 - 2 * σ ^ 2 * l ≠ 0 := hdisc.ne'
  have h2 : (√(κ ^ 2 - 2 * σ ^ 2 * l) + κ) * (exp (√(κ ^ 2 - 2 * σ ^ 2 * l) * t) - 1) +
      2 * √(κ ^ 2 - 2 * σ ^ 2 * l) ≠ 0 := by positivity
  have h3 : 2 * √(κ ^ 2 - 2 * σ ^ 2 * l) * exp ((√(κ ^ 2 - 2 * σ ^ 2 * l) + κ) * t / 2) /
      ((√(κ ^ 2 - 2 * σ ^ 2 * l) + κ) * (exp (√(κ ^ 2 - 2 * σ ^ 2 * l) * t) - 1) +
        2 * √(κ ^ 2 - 2 * σ ^ 2 * l)) ≠ 0 := by positivity
  unfold cirCumulantFun cirAFun cirBFun
  fun_prop (disch := assumption)

-- At `λ = 0` the derivative of the cumulant function is the mean `E[H_t]`.
private theorem hasDerivAt_cirCumulant_zero {κ η σ p₀ t : ℝ} (hκ : 0 < κ) (hσ : 0 < σ)
    (ht : 0 ≤ t) :
    HasDerivAt (cirCumulantFun κ η σ p₀ t) (η * t + (p₀ - η) * (1 - exp (-κ * t)) / κ) 0 := by
  have hg : HasDerivAt (fun l : ℝ => κ ^ 2 - 2 * σ ^ 2 * l) (-(2 * σ ^ 2 * 1)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_mul (2 * σ ^ 2)).const_sub (κ ^ 2)
  have hg0 : κ ^ 2 - 2 * σ ^ 2 * 0 ≠ 0 := by simp [hκ.ne']
  have hγ := hg.sqrt hg0
  have hs0 : √(κ ^ 2 - 2 * σ ^ 2 * 0) = κ := by simp [Real.sqrt_sq hκ.le]
  rw [hs0] at hγ
  have hN := (hγ.mul_const t).exp.sub_const 1
  have hD := ((hγ.add_const κ).mul hN).add (hγ.const_mul 2)
  have hnum := ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul hN
  have he1 : 1 ≤ exp (κ * t) := one_le_exp (mul_nonneg hκ.le ht)
  have hD0 : (√(κ ^ 2 - 2 * σ ^ 2 * 0) + κ) * (exp (√(κ ^ 2 - 2 * σ ^ 2 * 0) * t) - 1) +
      2 * √(κ ^ 2 - 2 * σ ^ 2 * 0) ≠ 0 := by
    rw [hs0]; nlinarith
  have hB := hnum.div hD hD0
  have hE := (((hγ.add_const κ).mul_const t).div_const 2).exp
  have hG := ((hγ.const_mul 2).mul hE).div hD hD0
  have hG0 : 2 * √(κ ^ 2 - 2 * σ ^ 2 * 0) * exp ((√(κ ^ 2 - 2 * σ ^ 2 * 0) + κ) * t / 2) /
      ((√(κ ^ 2 - 2 * σ ^ 2 * 0) + κ) * (exp (√(κ ^ 2 - 2 * σ ^ 2 * 0) * t) - 1) +
        2 * √(κ ^ 2 - 2 * σ ^ 2 * 0)) ≠ 0 := by
    rw [hs0]
    have : 0 < (κ + κ) * (exp (κ * t) - 1) + 2 * κ := by nlinarith
    positivity
  have hΛ := ((hG.log hG0).const_mul (2 * κ * η / σ ^ 2)).add (hB.mul_const p₀)
  refine hΛ.congr_deriv ?_
  simp only [Pi.div_apply, Pi.mul_apply, Pi.add_apply, id, mul_zero, sub_zero, zero_mul, add_zero,
    mul_one, Real.sqrt_sq hκ.le]
  have hee : exp ((κ + κ) * t / 2) = exp (κ * t) := by congr 1; ring
  rw [hee, show -κ * t = -(κ * t) by ring, exp_neg]
  have hepos := exp_pos (κ * t)
  have hσ0 := hσ.ne'
  field_simp
  ring

-- The minimizer statement for the total formulas on `(0, λc)`.
private theorem chernoff_minimizer_fun {κ η σ p₀ t : ℝ} (hκ : 0 < κ) (hη : 0 < η) (hσ : 0 < σ)
    (hp₀ : 0 ≤ p₀) (ht : 0 < t) (M : ℝ) :
    StrictConvexOn ℝ (Ioo 0 (κ ^ 2 / (2 * σ ^ 2))) (fun l => -l * M + cirCumulantFun κ η σ p₀ t l) ∧
    StrictMonoOn (deriv (cirCumulantFun κ η σ p₀ t)) (Ioo 0 (κ ^ 2 / (2 * σ ^ 2))) ∧
    (∫ s in (0 : ℝ)..t, (η + (p₀ - η) * exp (-κ * s)) < M →
      (M : EReal) < ⨆ l : Ioo (0 : ℝ) (κ ^ 2 / (2 * σ ^ 2)),
        ((deriv (cirCumulantFun κ η σ p₀ t) l : ℝ) : EReal) →
      ∃ l ∈ Ioo 0 (κ ^ 2 / (2 * σ ^ 2)), deriv (cirCumulantFun κ η σ p₀ t) l = M ∧
        ∀ l' ∈ Ioo 0 (κ ^ 2 / (2 * σ ^ 2)), IsMinOn (fun l => -l * M + cirCumulantFun κ η σ p₀ t l)
          (Ioo 0 (κ ^ 2 / (2 * σ ^ 2))) l' ↔ l' = l) ∧
    ((⨆ l : Ioo (0 : ℝ) (κ ^ 2 / (2 * σ ^ 2)), ((deriv (cirCumulantFun κ η σ p₀ t) l : ℝ) : EReal))
        ≤ M →
      StrictAntiOn (fun l => -l * M + cirCumulantFun κ η σ p₀ t l) (Ioo 0 (κ ^ 2 / (2 * σ ^ 2))) ∧
      ∀ l ∈ Ioo 0 (κ ^ 2 / (2 * σ ^ 2)), ¬ IsMinOn (fun l => -l * M + cirCumulantFun κ η σ p₀ t l)
        (Ioo 0 (κ ^ 2 / (2 * σ ^ 2))) l) := by
  set c := κ ^ 2 / (2 * σ ^ 2) with hcdef
  set Λ := cirCumulantFun κ η σ p₀ t with hΛdef
  set f : ℝ → ℝ := fun l => -l * M + Λ l with hfdef
  have hc : 0 < c := by positivity
  have hΛd : ∀ l, l < c → DifferentiableAt ℝ Λ l := fun l hl =>
    differentiableAt_cirCumulant hκ hσ ht.le hl
  have hconv : StrictConvexOn ℝ (Ioo 0 c) Λ := strictConvexOn_cirExponent hκ hη hσ hp₀ ht
  have hmono : StrictMonoOn (deriv Λ) (Ioo 0 c) :=
    hconv.strictMonoOn_deriv fun x hx => hΛd x hx.2
  have hfd : ∀ l, l < c → HasDerivAt f (deriv Λ l - M) l := fun l hl =>
    (((hasDerivAt_id l).neg.mul_const M).add (hΛd l hl).hasDerivAt).congr_deriv (by simp; ring)
  have hfc : ∀ a b, b < c → ContinuousOn f (Icc a b) := fun a b hb x hx =>
    (hfd x (hx.2.trans_lt hb)).continuousAt.continuousWithinAt
  -- `f` decreases strictly where `deriv Λ < M` and increases strictly where `deriv Λ > M`
  have hanti : ∀ a b, a < b → b < c → (∀ x ∈ Ioo a b, deriv Λ x < M) → f b < f a := by
    intro a b hab hb hx
    refine strictAntiOn_of_deriv_neg (convex_Icc a b) (hfc a b hb) (fun x hx' => ?_)
      ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
    rw [interior_Icc] at hx'
    rw [(hfd x (hx'.2.trans hb)).deriv]
    linarith [hx x hx']
  have hmon : ∀ a b, a < b → b < c → (∀ x ∈ Ioo a b, M < deriv Λ x) → f a < f b := by
    intro a b hab hb hx
    refine strictMonoOn_of_deriv_pos (convex_Icc a b) (hfc a b hb) (fun x hx' => ?_)
      ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
    rw [interior_Icc] at hx'
    rw [(hfd x (hx'.2.trans hb)).deriv]
    linarith [hx x hx']
  refine ⟨⟨convex_Ioo _ _, fun x hx y hy hxy a b ha hb hab => ?_⟩, hmono, fun hmean hsup => ?_,
    fun hsup => ?_⟩
  · have h := hconv.2 hx hy hxy ha hb hab
    simp only [hfdef, smul_eq_mul] at h ⊢
    nlinarith
  · -- existence by Darboux's theorem on `[0, b]`, where `deriv Λ b > M`
    obtain ⟨⟨b, hb⟩, hbM⟩ := lt_iSup_iff.1 hsup
    have hbM' : M < deriv Λ b := EReal.coe_lt_coe_iff.1 hbM
    have h0 : deriv Λ 0 < M := by
      rw [(hasDerivAt_cirCumulant_zero hκ hσ ht.le).deriv, ← integral_cirMean hκ.ne']
      exact hmean
    obtain ⟨l, hl, hlM⟩ := exists_hasDerivWithinAt_eq_of_gt_of_lt hb.1.le
      (fun x hx => (hΛd x (hx.2.trans_lt hb.2)).hasDerivAt.hasDerivWithinAt) h0 hbM'
    have hls : l ∈ Ioo 0 c := ⟨hl.1, hl.2.trans hb.2⟩
    have hmin : IsMinOn f (Ioo 0 c) l := by
      intro y hy
      rcases lt_trichotomy y l with h | h | h
      · exact (hanti y l h hls.2 fun x hx => hlM ▸ hmono ⟨hy.1.trans hx.1, hx.2.trans hls.2⟩
          hls hx.2).le
      · exact h ▸ le_rfl
      · exact (hmon l y h hy.2 fun x hx => hlM ▸ hmono hls
          ⟨hls.1.trans hx.1, hx.2.trans hy.2⟩ hx.1).le
    refine ⟨l, hls, hlM, fun l' hl' => ⟨fun h => ?_, fun h => h ▸ hmin⟩⟩
    have hz := (h.isLocalMin (Ioo_mem_nhds hl'.1 hl'.2)).hasDerivAt_eq_zero (hfd l' hl'.2)
    exact hmono.injOn hl' hls (by rw [hlM]; linarith)
  · -- `deriv Λ < M` throughout `(0, λc)`
    have hlt : ∀ x ∈ Ioo 0 c, deriv Λ x < M := by
      intro x hx
      have hx2 : (x + c) / 2 ∈ Ioo 0 c := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have h1 := hmono hx hx2 (by linarith [hx.2])
      have h2 : ((deriv Λ ((x + c) / 2) : ℝ) : EReal) ≤ M :=
        (le_iSup (fun i : Ioo (0 : ℝ) c => ((deriv Λ i : ℝ) : EReal)) ⟨_, hx2⟩).trans hsup
      exact h1.trans_le (EReal.coe_le_coe_iff.1 h2)
    have hsa : StrictAntiOn f (Ioo 0 c) := fun a ha b hb hab =>
      hanti a b hab hb.2 fun x hx => hlt x ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
    refine ⟨hsa, fun l hl hmin => ?_⟩
    have hl2 : (l + c) / 2 ∈ Ioo 0 c := ⟨by linarith [hl.1], by linarith [hl.2]⟩
    exact absurd (hmin hl2) (not_le.2 (hsa hl hl2 (by linarith [hl.2])))

/-! ### The coefficients on the page's domain -/

/-- **Parameters of a Cox–Ingersoll–Ross transmission rate.** The Cox–Ingersoll–Ross process
$dP_t = \kappa(\eta - P_t)\,dt + \sigma\sqrt{P_t}\,dW_t$ has a speed of mean reversion $\kappa$, a
long-run mean $\eta$ and a volatility $\sigma$. Requiring $\kappa$ and $\sigma$ to be positive, and
bundling the three parameters with these signs into one type, is introduced here. The type does not
require $\eta > 0$; the statements that need it assume it.

Source: as defined on the repository page
[Asymptotic susceptible fraction under CIR and Jacobi transmission rates](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/stochastic-epidemic-models/stochastic-differential-equation-models/stochastic-differential-epidemic-models/si-epidemics-with-stochastic-transmission-rate/asymptotic-susceptible-fraction-under-cir-and-jacobi-transmission-rates.md),
which credits L. A. Valencia, R. A. Morán-Vásquez and D. H. Cataño Salazar, [*Modeling
transmission intensity in SI epidemics via CIR and Jacobi processes: Asymptotic results and
preliminary intervention strategies*, Mathematical Biosciences and Engineering 23 (2026),
1995–2017][valencia2026modeling], with locators from its preprint version, arXiv:2604.02224 (2026)
(Proposition 2.1, Theorems 2.2–2.3, Lemmas 2.4–2.5, Propositions 2.6–2.7, Corollary 2.8,
Proposition 2.9) (not read; unverified). -/
structure CIRParams where
  /-- The speed of mean reversion $\kappa$. -/
  κ : ℝ
  /-- The long-run mean $\eta$. -/
  η : ℝ
  /-- The volatility $\sigma$. -/
  σ : ℝ
  κ_pos : 0 < κ
  σ_pos : 0 < σ

namespace CIRParams

/-- **Critical exponent of the Laplace transform of the integrated CIR intensity.**
$\lambda_c = \kappa^2/(2\sigma^2)$.

Source: as defined on the repository page
[Asymptotic susceptible fraction under CIR and Jacobi transmission rates](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/stochastic-epidemic-models/stochastic-differential-equation-models/stochastic-differential-epidemic-models/si-epidemics-with-stochastic-transmission-rate/asymptotic-susceptible-fraction-under-cir-and-jacobi-transmission-rates.md),
which credits L. A. Valencia, R. A. Morán-Vásquez and D. H. Cataño Salazar, [*Modeling
transmission intensity in SI epidemics via CIR and Jacobi processes: Asymptotic results and
preliminary intervention strategies*, Mathematical Biosciences and Engineering 23 (2026),
1995–2017][valencia2026modeling], with locators from its preprint version, arXiv:2604.02224 (2026)
(Proposition 2.1, Theorems 2.2–2.3, Lemmas 2.4–2.5, Propositions 2.6–2.7, Corollary 2.8,
Proposition 2.9) (not read; unverified). -/
noncomputable def criticalRate (p : CIRParams) : ℝ :=
  p.κ ^ 2 / (2 * p.σ ^ 2)

/-- **Coefficient $B$ of the Laplace transform of the integrated CIR intensity.** For
$0 < \lambda < \lambda_c$ and $t \ge 0$, with $\gamma = \sqrt{\kappa^2 - 2\sigma^2\lambda} > 0$,
$B(t, \lambda) = 2\lambda(e^{\gamma t} - 1)/((\gamma + \kappa)(e^{\gamma t} - 1) + 2\gamma)$.

Source: as defined on the repository page
[Asymptotic susceptible fraction under CIR and Jacobi transmission rates](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/stochastic-epidemic-models/stochastic-differential-equation-models/stochastic-differential-epidemic-models/si-epidemics-with-stochastic-transmission-rate/asymptotic-susceptible-fraction-under-cir-and-jacobi-transmission-rates.md),
which credits L. A. Valencia, R. A. Morán-Vásquez and D. H. Cataño Salazar, [*Modeling
transmission intensity in SI epidemics via CIR and Jacobi processes: Asymptotic results and
preliminary intervention strategies*, Mathematical Biosciences and Engineering 23 (2026),
1995–2017][valencia2026modeling], with locators from its preprint version, arXiv:2604.02224 (2026)
(Proposition 2.1, Theorems 2.2–2.3, Lemmas 2.4–2.5, Propositions 2.6–2.7, Corollary 2.8,
Proposition 2.9) (not read; unverified). -/
noncomputable def B (p : CIRParams) (l : Ioo (0 : ℝ) p.criticalRate) (t : ℝ≥0) : ℝ :=
  cirBFun p.κ p.σ l t

/-- **Coefficient $A$ of the Laplace transform of the integrated CIR intensity.** For
$0 < \lambda < \lambda_c$ and $t \ge 0$, with $\gamma = \sqrt{\kappa^2 - 2\sigma^2\lambda} > 0$,
$A(t, \lambda) = (2\kappa\eta/\sigma^2)
\ln(2\gamma e^{(\gamma + \kappa)t/2}/((\gamma + \kappa)(e^{\gamma t} - 1) + 2\gamma))$, the
logarithm of a positive number.

Source: as defined on the repository page
[Asymptotic susceptible fraction under CIR and Jacobi transmission rates](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/stochastic-epidemic-models/stochastic-differential-equation-models/stochastic-differential-epidemic-models/si-epidemics-with-stochastic-transmission-rate/asymptotic-susceptible-fraction-under-cir-and-jacobi-transmission-rates.md),
which credits L. A. Valencia, R. A. Morán-Vásquez and D. H. Cataño Salazar, [*Modeling
transmission intensity in SI epidemics via CIR and Jacobi processes: Asymptotic results and
preliminary intervention strategies*, Mathematical Biosciences and Engineering 23 (2026),
1995–2017][valencia2026modeling], with locators from its preprint version, arXiv:2604.02224 (2026)
(Proposition 2.1, Theorems 2.2–2.3, Lemmas 2.4–2.5, Propositions 2.6–2.7, Corollary 2.8,
Proposition 2.9) (not read; unverified). -/
noncomputable def A (p : CIRParams) (l : Ioo (0 : ℝ) p.criticalRate) (t : ℝ≥0) : ℝ :=
  cirAFun p.κ p.η p.σ l t

/-- **Cumulant function of the integrated CIR intensity.**
$\Lambda_t(\lambda) = A(t, \lambda) + B(t, \lambda)p_0$ for $0 < \lambda < \lambda_c$ and $t \ge 0$.

Source: as defined on the repository page
[Asymptotic susceptible fraction under CIR and Jacobi transmission rates](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/stochastic-epidemic-models/stochastic-differential-equation-models/stochastic-differential-epidemic-models/si-epidemics-with-stochastic-transmission-rate/asymptotic-susceptible-fraction-under-cir-and-jacobi-transmission-rates.md),
which credits L. A. Valencia, R. A. Morán-Vásquez and D. H. Cataño Salazar, [*Modeling
transmission intensity in SI epidemics via CIR and Jacobi processes: Asymptotic results and
preliminary intervention strategies*, Mathematical Biosciences and Engineering 23 (2026),
1995–2017][valencia2026modeling], with locators from its preprint version, arXiv:2604.02224 (2026)
(Proposition 2.1, Theorems 2.2–2.3, Lemmas 2.4–2.5, Propositions 2.6–2.7, Corollary 2.8,
Proposition 2.9) (not read; unverified). -/
noncomputable def cumulant (p : CIRParams) (p₀ : ℝ) (t : ℝ≥0)
    (l : Ioo (0 : ℝ) p.criticalRate) : ℝ :=
  p.A l t + p.B l t * p₀

/-- **Derivative in the exponent of the cumulant function of the integrated CIR intensity.**
$\partial_\lambda \Lambda_t(\lambda)$ for $0 < \lambda < \lambda_c$ and $t \ge 0$.

Source: as defined on the repository page
[Asymptotic susceptible fraction under CIR and Jacobi transmission rates](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/stochastic-epidemic-models/stochastic-differential-equation-models/stochastic-differential-epidemic-models/si-epidemics-with-stochastic-transmission-rate/asymptotic-susceptible-fraction-under-cir-and-jacobi-transmission-rates.md),
which credits L. A. Valencia, R. A. Morán-Vásquez and D. H. Cataño Salazar, [*Modeling
transmission intensity in SI epidemics via CIR and Jacobi processes: Asymptotic results and
preliminary intervention strategies*, Mathematical Biosciences and Engineering 23 (2026),
1995–2017][valencia2026modeling], with locators from its preprint version, arXiv:2604.02224 (2026)
(Proposition 2.1, Theorems 2.2–2.3, Lemmas 2.4–2.5, Propositions 2.6–2.7, Corollary 2.8,
Proposition 2.9) (not read; unverified). -/
noncomputable def cumulantSlope (p : CIRParams) (p₀ : ℝ) (t : ℝ≥0)
    (l : Ioo (0 : ℝ) p.criticalRate) : ℝ :=
  deriv (cirCumulantFun p.κ p.η p.σ p₀ t) l

/-- **Chernoff exponent of the integrated CIR intensity.** $-\lambda M + \Lambda_t(\lambda)$ for a
threshold $M$, $0 < \lambda < \lambda_c$ and $t \ge 0$.

Source: as defined on the repository page
[Asymptotic susceptible fraction under CIR and Jacobi transmission rates](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/stochastic-epidemic-models/stochastic-differential-equation-models/stochastic-differential-epidemic-models/si-epidemics-with-stochastic-transmission-rate/asymptotic-susceptible-fraction-under-cir-and-jacobi-transmission-rates.md),
which credits L. A. Valencia, R. A. Morán-Vásquez and D. H. Cataño Salazar, [*Modeling
transmission intensity in SI epidemics via CIR and Jacobi processes: Asymptotic results and
preliminary intervention strategies*, Mathematical Biosciences and Engineering 23 (2026),
1995–2017][valencia2026modeling], with locators from its preprint version, arXiv:2604.02224 (2026)
(Proposition 2.1, Theorems 2.2–2.3, Lemmas 2.4–2.5, Propositions 2.6–2.7, Corollary 2.8,
Proposition 2.9) (not read; unverified). -/
noncomputable def chernoffExponent (p : CIRParams) (p₀ : ℝ) (t : ℝ≥0) (M : ℝ)
    (l : Ioo (0 : ℝ) p.criticalRate) : ℝ :=
  -(l : ℝ) * M + p.cumulant p₀ t l

-- The critical exponent in the form used by the calculus.
private theorem criticalRate_eq (p : CIRParams) : p.criticalRate = p.κ ^ 2 / (2 * p.σ ^ 2) := by
  unfold criticalRate; rfl

-- `λ < λc` in the form used by the calculus.
private theorem lt_criticalRate (p : CIRParams) (l : Ioo (0 : ℝ) p.criticalRate) :
    (l : ℝ) < p.κ ^ 2 / (2 * p.σ ^ 2) :=
  p.criticalRate_eq ▸ l.2.2

/-- **Riccati equations of the Laplace transform of the integrated CIR intensity.** For
$0 < \lambda < \lambda_c$, $A$ and $B$ are the solutions of the Riccati system
$\partial_t B = \tfrac12\sigma^2 B^2 - \kappa B + \lambda$, $\partial_t A = \kappa\eta B$,
$A(0, \lambda) = B(0, \lambda) = 0$.

The following readings are introduced here. The statement is that $A$ and $B$ satisfy the system,
with right derivatives in $t$ at every $t \ge 0$.

Source: as stated on the repository page
[Asymptotic susceptible fraction under CIR and Jacobi transmission rates](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/stochastic-epidemic-models/stochastic-differential-equation-models/stochastic-differential-epidemic-models/si-epidemics-with-stochastic-transmission-rate/asymptotic-susceptible-fraction-under-cir-and-jacobi-transmission-rates.md),
which credits L. A. Valencia, R. A. Morán-Vásquez and D. H. Cataño Salazar, [*Modeling
transmission intensity in SI epidemics via CIR and Jacobi processes: Asymptotic results and
preliminary intervention strategies*, Mathematical Biosciences and Engineering 23 (2026),
1995–2017][valencia2026modeling], with locators from its preprint version, arXiv:2604.02224 (2026)
(Proposition 2.1, Theorems 2.2–2.3, Lemmas 2.4–2.5, Propositions 2.6–2.7, Corollary 2.8,
Proposition 2.9) (not read; unverified). -/
theorem riccati (p : CIRParams) (l : Ioo (0 : ℝ) p.criticalRate) :
    p.B l 0 = 0 ∧ p.A l 0 = 0 ∧ ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (fun s : ℝ => p.B l s.toNNReal)
        (p.σ ^ 2 / 2 * p.B l t.toNNReal ^ 2 - p.κ * p.B l t.toNNReal + l) (Ici t) t ∧
      HasDerivWithinAt (fun s : ℝ => p.A l s.toNNReal) (p.κ * p.η * p.B l t.toNNReal)
        (Ici t) t := by
  obtain ⟨hB0, hA0, hd⟩ := riccati_fun (η := p.η) p.κ_pos p.σ_pos l.2.1 (p.lt_criticalRate l)
  have hEq : ∀ {f : ℝ → ℝ} (t : ℝ), 0 ≤ t → EqOn (fun s : ℝ => f s.toNNReal) f (Ici t) :=
    fun t ht s hs => by simp only [Real.coe_toNNReal _ (ht.trans hs)]
  refine ⟨by simpa [B] using hB0, by simpa [A] using hA0, fun t ht => ⟨?_, ?_⟩⟩
  · have h := ((hd t ht).1.hasDerivWithinAt (s := Ici t)).congr (hEq t ht)
      (by simp only [Real.coe_toNNReal _ ht])
    simpa only [B, Real.coe_toNNReal _ ht] using h
  · have h := ((hd t ht).2.hasDerivWithinAt (s := Ici t)).congr (hEq t ht)
      (by simp only [Real.coe_toNNReal _ ht])
    simpa only [A, B, Real.coe_toNNReal _ ht] using h

/-- **The slope is the derivative of the cumulant function.** For $0 < \lambda < \lambda_c$ and
$t \ge 0$, $\partial_\lambda \Lambda_t(\lambda)$ is the limit of the difference quotients
$(\Lambda_t(\mu) - \Lambda_t(\lambda))/(\mu - \lambda)$ as $\mu \to \lambda$ in
$(0, \lambda_c) \setminus \{\lambda\}$.

Source: derived here from the repository page
[Asymptotic susceptible fraction under CIR and Jacobi transmission rates](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/stochastic-epidemic-models/stochastic-differential-equation-models/stochastic-differential-epidemic-models/si-epidemics-with-stochastic-transmission-rate/asymptotic-susceptible-fraction-under-cir-and-jacobi-transmission-rates.md). -/
theorem tendsto_slope_cumulant (p : CIRParams) (p₀ : ℝ) (t : ℝ≥0)
    (l : Ioo (0 : ℝ) p.criticalRate) :
    Tendsto (fun x : Ioo (0 : ℝ) p.criticalRate =>
        (p.cumulant p₀ t x - p.cumulant p₀ t l) / ((x : ℝ) - l)) (𝓝[≠] l)
      (𝓝 (p.cumulantSlope p₀ t l)) := by
  have hd := (differentiableAt_cirCumulant (η := p.η) (p₀ := p₀) p.κ_pos p.σ_pos t.2
    (p.lt_criticalRate l)).hasDerivAt
  have h := (hasDerivAt_iff_tendsto_slope.1 hd).comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (continuous_subtype_val.tendsto l |>.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun x hx => mem_compl_singleton_iff.2 fun h =>
        mem_compl_singleton_iff.1 hx (Subtype.ext h)))
  refine h.congr fun x => ?_
  simp only [Function.comp_apply, slope_def_field, cumulant, A, B, cirCumulantFun]
  rfl

/-- **Minimizer of the Chernoff exponent of the integrated CIR intensity.** Write
$\Lambda_t(\lambda) = A(t, \lambda) + B(t, \lambda)p_0$ and
$\Lambda_t'(\lambda_c-) = \lim_{\lambda \uparrow \lambda_c} \partial_\lambda \Lambda_t(\lambda)$.
The exponent $-\lambda M + \Lambda_t(\lambda)$ is strictly convex in $\lambda$, and if
$\mathbb E_{p_0}[H_t] < M < \Lambda_t'(\lambda_c-)$ it has a unique minimizer
$\lambda^*(M) \in (0, \lambda_c)$, the solution of $\partial_\lambda \Lambda_t(\lambda) = M$, which
increases strictly in $M$ on that interval. For $M \ge \Lambda_t'(\lambda_c-)$ the infimum over
$(0, \lambda_c)$ is approached as $\lambda \uparrow \lambda_c$ and is not attained.

The following readings are introduced here. The parameters satisfy $\eta > 0$, $p_0 \ge 0$ and
$t > 0$, and the exponent is considered on $(0, \lambda_c)$. Strict convexity is stated as the
strict inequality between the exponent at a point $a\lambda_1 + b\lambda_2$ and the chord, for
$\lambda_1 \ne \lambda_2$ in $(0, \lambda_c)$ and $a, b > 0$ with $a + b = 1$. The limit
$\Lambda_t'(\lambda_c-)$ is read as the supremum of $\partial_\lambda \Lambda_t$ over
$(0, \lambda_c)$ in the extended reals, which is the limit because $\partial_\lambda \Lambda_t$
increases; its finiteness is not part of the statement. The mean $\mathbb E_{p_0}[H_t]$ is read
through its formula $\int_0^t [\eta + (p_0 - \eta)e^{-\kappa s}]\,ds$, the mean of the integrated
intensity proved above. The strict increase of $\lambda^*(M)$ in $M$ is read as the strict
increase of $\partial_\lambda \Lambda_t$ on $(0, \lambda_c)$, which maps $\lambda^*(M)$ to $M$, and
the infimum being approached as $\lambda \uparrow \lambda_c$ and not attained is read as the strict
decrease of the exponent on $(0, \lambda_c)$ with no minimizer there.

Source: as stated on the repository page
[Asymptotic susceptible fraction under CIR and Jacobi transmission rates](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/stochastic-epidemic-models/stochastic-differential-equation-models/stochastic-differential-epidemic-models/si-epidemics-with-stochastic-transmission-rate/asymptotic-susceptible-fraction-under-cir-and-jacobi-transmission-rates.md),
which credits L. A. Valencia, R. A. Morán-Vásquez and D. H. Cataño Salazar, [*Modeling
transmission intensity in SI epidemics via CIR and Jacobi processes: Asymptotic results and
preliminary intervention strategies*, Mathematical Biosciences and Engineering 23 (2026),
1995–2017][valencia2026modeling], with locators from its preprint version, arXiv:2604.02224 (2026)
(Proposition 2.1, Theorems 2.2–2.3, Lemmas 2.4–2.5, Propositions 2.6–2.7, Corollary 2.8,
Proposition 2.9) (not read; unverified). -/
theorem chernoff_minimizer (p : CIRParams) (hη : 0 < p.η) {p₀ : ℝ} (hp₀ : 0 ≤ p₀) {t : ℝ≥0}
    (ht : 0 < t) (M : ℝ) :
    (∀ x y z : Ioo (0 : ℝ) p.criticalRate, x ≠ y → ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      (z : ℝ) = a * x + b * y → p.chernoffExponent p₀ t M z <
        a * p.chernoffExponent p₀ t M x + b * p.chernoffExponent p₀ t M y) ∧
    StrictMono (p.cumulantSlope p₀ t) ∧
    (∫ s in (0 : ℝ)..t, (p.η + (p₀ - p.η) * exp (-p.κ * s)) < M →
      (M : EReal) < ⨆ l, ((p.cumulantSlope p₀ t l : ℝ) : EReal) →
      ∃ l, p.cumulantSlope p₀ t l = M ∧
        ∀ l', IsMinOn (p.chernoffExponent p₀ t M) univ l' ↔ l' = l) ∧
    ((⨆ l, ((p.cumulantSlope p₀ t l : ℝ) : EReal)) ≤ M →
      StrictAnti (p.chernoffExponent p₀ t M) ∧
      ∀ l, ¬ IsMinOn (p.chernoffExponent p₀ t M) univ l) := by
  obtain ⟨hconv, hmono, hex, hnot⟩ := chernoff_minimizer_fun p.κ_pos hη p.σ_pos hp₀
    (t := t) (by exact_mod_cast ht) M
  have hval : ∀ l : Ioo (0 : ℝ) p.criticalRate, p.chernoffExponent p₀ t M l =
      -(l : ℝ) * M + cirCumulantFun p.κ p.η p.σ p₀ t l := fun l => rfl
  have hmem : ∀ x : ℝ, x ∈ Ioo 0 (p.κ ^ 2 / (2 * p.σ ^ 2)) → x ∈ Ioo 0 p.criticalRate :=
    fun x hx => p.criticalRate_eq ▸ hx
  have hmin : ∀ l : Ioo (0 : ℝ) p.criticalRate, IsMinOn (p.chernoffExponent p₀ t M) univ l ↔
      IsMinOn (fun x => -x * M + cirCumulantFun p.κ p.η p.σ p₀ t x)
        (Ioo 0 (p.κ ^ 2 / (2 * p.σ ^ 2))) l := by
    intro l
    simp only [isMinOn_iff, mem_univ, true_implies, hval]
    exact ⟨fun h y hy => h ⟨y, hmem y hy⟩, fun h y => h y ⟨y.2.1, p.lt_criticalRate y⟩⟩
  refine ⟨fun x y z hxy a b ha hb hab hz => ?_, fun x y hxy => hmono x.2 y.2 hxy,
    fun hmean hsup => ?_, fun hsup => ?_⟩
  · have h := hconv.2 x.2 y.2 (fun h => hxy (Subtype.ext h)) ha hb hab
    simp only [smul_eq_mul] at h
    rw [hval, hval, hval, hz]
    exact h
  · obtain ⟨l, hl, hlM, huniq⟩ := hex hmean hsup
    refine ⟨⟨l, hmem l hl⟩, hlM, fun l' => ?_⟩
    rw [hmin l', huniq l' ⟨l'.2.1, p.lt_criticalRate l'⟩, Subtype.ext_iff]
  · obtain ⟨hanti, -⟩ := hnot hsup
    refine ⟨fun x y hxy => ?_, fun l hl => ?_⟩
    · simpa only [hval] using hanti ⟨x.2.1, p.lt_criticalRate x⟩ ⟨y.2.1, p.lt_criticalRate y⟩ hxy
    · have hl2 : ((l : ℝ) + p.criticalRate) / 2 ∈ Ioo 0 p.criticalRate :=
        ⟨by linarith [l.2.1, l.2.2], by linarith [l.2.2]⟩
      have h := isMinOn_iff.1 hl ⟨_, hl2⟩ (mem_univ _)
      rw [hval, hval] at h
      have hl2' : ((l : ℝ) + p.criticalRate) / 2 ∈ Ioo 0 (p.κ ^ 2 / (2 * p.σ ^ 2)) :=
        p.criticalRate_eq ▸ hl2
      exact absurd h (not_le.2 (hanti ⟨l.2.1, p.lt_criticalRate l⟩ hl2'
        (by linarith [l.2.2])))

end CIRParams

end Domains.Biology.Epidemiology.SIRandomTransmissionRate
