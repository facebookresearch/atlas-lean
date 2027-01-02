/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.TimeSinceImmunizationSIR
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-!
# Host age and time since immunization

The host and the immune cohort both age at unit speed. Along a host characteristic, the
upper limit of each immune population integral moves when the window depends on age.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Epidemiology.TimeSinceImmunizationSIR

open MeasureTheory Set Filter Topology

variable {m : ℕ} {U : ℝ → ℝ → ℝ}

-- At a degenerate interval only the derivative of its width contributes.
private theorem strip_derivative (hU : ContDiff ℝ 1 (Function.uncurry U))
    {a b : ℝ → ℝ} {da db : ℝ} (ha : HasDerivAt a da 0) (hb : HasDerivAt b db 0)
    (he : b 0 = a 0) : HasDerivAt (fun s => ∫ τ in a s..b s, U s τ)
      ((db - da) * U 0 (a 0)) 0 := by
  let G := fun q : (ℝ × ℝ × ℝ) × ℝ => U q.1.1 (q.1.2.1 * q.2 + q.1.2.2)
  have hG : ContDiff ℝ 1 G :=
    hU.comp (f := fun q : (ℝ × ℝ × ℝ) × ℝ => (q.1.1, q.1.2.1 * q.2 + q.1.2.2)) (by fun_prop)
  let avg := fun p : ℝ × ℝ × ℝ => ∫ r in (0 : ℝ)..1, G (p, r)
  have havg : ContDiff ℝ 1 avg :=
    ContDiff.parametric_intervalIntegral (n := 1) (μ := volume) hG
  have hpath := (hasDerivAt_id' (0 : ℝ)).prodMk ((hb.fun_sub ha).prodMk ha)
  have hd := ((havg.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt 0 hpath)
  have h := (hb.fun_sub ha).fun_mul hd
  have hs (s : ℝ) : (b s - a s) * avg (s, b s - a s, a s) = ∫ τ in a s..b s, U s τ := by
    simpa only [smul_eq_mul, mul_zero, zero_add, mul_one, sub_add_cancel] using
      intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1) (U s) (b s - a s) (a s)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s => (hs s).symm)).congr_deriv ?_
  simp [he, avg, G]

-- Integrate the derivative along the characteristic on a fixed interval of starting ages.
private theorem translated_integral (hU : ContDiff ℝ 1 (Function.uncurry U))
    {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (ht : ∀ τ ∈ Ioo 0 T, HasDerivAt (fun s => U s (τ + s)) (f τ) 0) :
    HasDerivAt (fun s => ∫ τ in s..T + s, U s τ) (∫ τ in 0..T, f τ) 0 := by
  let g := fun s τ : ℝ => U s (τ + s)
  have hg : ContDiff ℝ 1 (Function.uncurry g) :=
    hU.comp (f := fun q : ℝ × ℝ => (q.1, q.2 + q.1)) (by fun_prop)
  have hd := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (f := g)
    (x₀ := 0) (a := 0) (b := T) univ_mem hg.contDiffOn).hasDerivAt
  have he (s : ℝ) : (∫ τ in 0..T, g s τ) = ∫ τ in s..T + s, U s τ := by
    simpa only [zero_add] using intervalIntegral.integral_comp_add_right (a := 0) (b := T) (U s) s
  rw [funext he] at hd
  refine hd.congr_deriv ?_
  have hc : Continuous (fun τ => fderiv ℝ (fun s => g s τ) 0) := by
    have h (τ : ℝ) : fderiv ℝ (fun s => g s τ) 0 =
        fderiv ℝ (Function.uncurry g) (0, τ) ∘L ContinuousLinearMap.inl ℝ ℝ ℝ := by
      have hh := (hg.differentiable one_ne_zero (0, τ)).hasFDerivAt
      exact (hh.comp (0 : ℝ) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : ℝ) τ)).fderiv
    simp_rw [h]
    exact ((hg.continuous_fderiv one_ne_zero).comp
      (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable _ _) 1]
  exact intervalIntegral.integral_congr_Ioo_of_le hT fun τ hτ => (ht τ hτ).deriv

/-- **Moving immunity window.** Write `s` for elapsed time along an ageing host cohort. For a
`C¹` density `U`, assume the derivative along `(s,τ+s)` at zero is `f τ` for `0 < τ < L(0)`.
If `L(0) ≥ 0` and the window length has derivative `v` at zero, then the immune population has
derivative `U(0,0) + (v - 1) U(0,L(0)) + ∫₀ᴸ⁽⁰⁾ f(τ) dτ`. This includes a zero-length window.
Derived here. -/
private theorem hasDerivAt_movingWindow (hU : ContDiff ℝ 1 (Function.uncurry U))
    {L : ℝ → ℝ} {v : ℝ} (hL : HasDerivAt L v 0) (hT : 0 ≤ L 0) {f : ℝ → ℝ}
    (ht : ∀ τ ∈ Ioo 0 (L 0), HasDerivAt (fun s => U s (τ + s)) (f τ) 0) :
    HasDerivAt (fun s => ∫ τ in 0..L s, U s τ)
      (U 0 0 + (v - 1) * U 0 (L 0) + ∫ τ in 0..L 0, f τ) 0 := by
  have h₁ := strip_derivative hU (hasDerivAt_const (0 : ℝ) (0 : ℝ)) (hasDerivAt_id' 0) rfl
  have h₂ := translated_integral hU hT ht
  have h₃ := strip_derivative hU ((hasDerivAt_id' (0 : ℝ)).const_add (L 0)) hL (by simp)
  refine (((h₁.fun_add h₂).fun_add h₃).congr_of_eventuallyEq
    (Eventually.of_forall ?_)).congr_deriv ?_
  · intro s
    have hc : Continuous (U s) := hU.continuous.comp (continuous_const.prodMk continuous_id)
    dsimp only
    rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  · simp only [add_zero]
    ring

/-- **Continuous host age.** At host age `a`, `M a` gives rates, susceptibilities and window
lengths, and `X a` the trajectory. The nonnegative dose `p j t a` is the control evaluated on
the population. In the interior of the time and host-age domains the derivative in `s` along
`(t+s,a+s)` implements `∂t + ∂a`. For recovered and vaccinated densities, time since acquisition
also increases by `s`. Susceptibles receive the endpoint densities themselves. No initial or
newborn profile is prescribed.

Source: R. M. Colombo and M. Garavello, *Infectious Diseases Spreading Fought by Multiple
Vaccines Having a Prescribed Time Effect*, Acta Biotheoretica 71 (2023), article 1,
arXiv:2112.14626, §§3–4 (not read; unverified). -/
structure IsHostAgeSolution (M : ℝ → Model m) (p : Fin m → ℝ → ℝ → ℝ) (Tend : ℝ)
    (X : ℝ → Trajectory m) : Prop where
  /-- The recovery and vaccination windows are nonnegative. -/
  windows : ∀ a > 0, 0 ≤ (M a).TR ∧ ∀ j, 0 ≤ (M a).T j
  /-- Nonnegative administration rates. -/
  doses : ∀ j t a, t ∈ Ioo 0 Tend → 0 < a → 0 ≤ p j t a
  /-- Losses to infection and dosing and returns from the ends of the windows. -/
  susceptible : ∀ t ∈ Ioo 0 Tend, ∀ a > 0,
    HasDerivAt (fun s => (X (a + s)).S (t + s))
      (-((M a).ρS * (X a).I t * (X a).S t) + (X a).R t (M a).TR +
        ∑ j, (X a).V j t ((M a).T j) - ∑ j, p j t a) 0
  /-- Primary and residual susceptibility contribute to the same incidence. -/
  infected : ∀ t ∈ Ioo 0 Tend, ∀ a > 0,
    HasDerivAt (fun s => (X (a + s)).I (t + s))
      ((M a).weightedSusceptibles (X a) t * (X a).I t -
        (M a).θ * (X a).I t - (M a).μ * (X a).I t) 0
  /-- Recovery inflow and transport until expiry. -/
  recovered : ∀ t ∈ Ioo 0 Tend, ∀ a > 0,
    (X a).R t 0 = (M a).θ * (X a).I t ∧ ∀ τ ∈ Ioo 0 (M a).TR,
      HasDerivAt (fun s => (X (a + s)).R (t + s) (τ + s))
        (-((M a).ρR τ * (X a).R t τ * (X a).I t)) 0
  /-- Vaccine-specific inflow and transport until expiry. -/
  vaccinated : ∀ t ∈ Ioo 0 Tend, ∀ a > 0, ∀ j,
    (X a).V j t 0 = p j t a ∧ ∀ τ ∈ Ioo 0 ((M a).T j),
      HasDerivAt (fun s => (X (a + s)).V j (t + s) (τ + s))
        (-((M a).ρV j τ * (X a).V j t τ * (X a).I t)) 0

/-- **Population balance along an ageing host cohort.** For a continuous-age solution at an
interior time `t` and age `a > 0`, assume the immune densities along the cohort are `C¹` in
elapsed time and time since acquisition, and that the window lengths have derivatives `vR`,
`v j` in host age. The material derivative of the population is `-μ I` plus each endpoint
density times its window derivative. In particular only the mortality term remains for fixed
windows. The moving-endpoint correction is derived here. -/
theorem IsHostAgeSolution.population {M : ℝ → Model m} {p : Fin m → ℝ → ℝ → ℝ} {Tend : ℝ}
    {X : ℝ → Trajectory m} (h : IsHostAgeSolution M p Tend X) {t a : ℝ} (ht : t ∈ Ioo 0 Tend)
    (ha : 0 < a) (hR : ContDiff ℝ 1 (fun q : ℝ × ℝ => (X (a + q.1)).R (t + q.1) q.2))
    (hV : ∀ j, ContDiff ℝ 1 (fun q : ℝ × ℝ => (X (a + q.1)).V j (t + q.1) q.2))
    {vR : ℝ} {v : Fin m → ℝ} (hTR : HasDerivAt (fun y => (M y).TR) vR a)
    (hT : ∀ j, HasDerivAt (fun y => (M y).T j) (v j) a) :
    HasDerivAt (fun s => (M (a + s)).totalPopulation (X (a + s)) (t + s))
      (-((M a).μ * (X a).I t) + vR * (X a).R t (M a).TR +
        ∑ j, v j * (X a).V j t ((M a).T j)) 0 := by
  have hage := (hasDerivAt_id' (0 : ℝ)).const_add a
  have dR : HasDerivAt (fun s => (M (a + s)).TR) vR 0 := by
    simpa [Function.comp_def] using hTR.comp_of_eq 0 hage (by simp)
  have dV (j : Fin m) : HasDerivAt (fun s => (M (a + s)).T j) (v j) 0 := by
    simpa [Function.comp_def] using (hT j).comp_of_eq 0 hage (by simp)
  have dr := hasDerivAt_movingWindow (U := fun s τ => (X (a + s)).R (t + s) τ)
    (f := fun τ => -((M a).ρR τ * (X a).R t τ * (X a).I t)) hR dR
    (by simpa using (h.windows a ha).1) (by simpa using (h.recovered t ht a ha).2)
  simp only [add_zero, (h.recovered t ht a ha).1, intervalIntegral.integral_neg,
    intervalIntegral.integral_mul_const] at dr
  have dv (j : Fin m) := hasDerivAt_movingWindow
    (U := fun s τ => (X (a + s)).V j (t + s) τ)
    (f := fun τ => -((M a).ρV j τ * (X a).V j t τ * (X a).I t)) (hV j) (dV j)
    (by simpa using (h.windows a ha).2 j) (by simpa using (h.vaccinated t ht a ha j).2)
  simp only [add_zero, fun j => (h.vaccinated t ht a ha j).1, intervalIntegral.integral_neg,
    intervalIntegral.integral_mul_const] at dv
  refine ((((h.susceptible t ht a ha).fun_add (h.infected t ht a ha)).fun_add dr).fun_add
    (HasDerivAt.fun_sum fun j _ => dv j)).congr_deriv ?_
  simp only [Model.weightedSusceptibles, sub_mul, one_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul]
  ring

end Domains.Biology.Epidemiology.TimeSinceImmunizationSIR
