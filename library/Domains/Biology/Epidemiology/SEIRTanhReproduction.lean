/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SEIR
public import MathlibExt.Analysis.SpecialFunctions.ArtanhBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Domains.Biology.Epidemiology.SIRExistence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The SEIR model with a hyperbolic-tangent reproduction number

In a closed population of size `N`, with latency rate `σ` (the source's `α`, mean latent period
`A = 1 / σ`) and removal rate `γ` (mean infectious period `C = 1 / γ`), the SEIR model driven by
a time-varying effective reproduction number `R(t)` is

  `S' = -R(t) γ S I / N`,  `E' = R(t) γ S I / N - σ E`,  `I' = σ E - γ I`,  `𝓡' = γ I`,

the closed SEIR model of `Domains/Biology/Epidemiology/SEIR.lean` with contact rate
`β(t) = R(t) γ`. The removed compartment is written `𝓡` (`Rec` in Lean) to keep it apart from
the reproduction number. Interventions are described by the hyperbolic-tangent ansatz

  `R(t) = R₀ - (1 + tanh ((t - t*) / T)) / 2 * (R₀ - Rₜ)`,

with the basic reproduction number `R₀` before the interventions, the reproduction number `Rₜ`
under them, the adaptation time `t*` (the midpoint of the transition) and the transition time
`T > 0` (its duration scale).

## Main definitions

* `reproductionNumber R₀ Rt tStar T`: the hyperbolic-tangent ansatz.
* `IsSolution R σ γ N S E I Rec`: the SEIR system driven by `R`, with two-sided derivatives at
  every time `t ≥ 0`.

## Main results

* `reproductionNumber_tStar`, `tendsto_reproductionNumber_atBot`,
  `tendsto_reproductionNumber_atTop`, `hasDerivAt_reproductionNumber`,
  `deriv_reproductionNumber_tStar`: `R(t*) = (R₀ + Rₜ) / 2`, `R(t) → R₀` as `t → -∞` and
  `R(t) → Rₜ` as `t → +∞` for `T > 0`, and `R'(t*) = -(R₀ - Rₜ) / (2 T)`.
* `strictAnti_reproductionNumber`, `reproductionNumber_mem_Icc`: for `T > 0` and `Rₜ < R₀` the
  ansatz decreases strictly, and for `Rₜ ≤ R₀` it stays in `[Rₜ, R₀]`.
* `isSolution_const_iff`: a constant reproduction number `c` gives exactly the closed SEIR model
  with transmission rate `c γ`, so the constant-rate theory of `SEIR` applies to it.
* `IsSolution.total_eq`: `S + E + I + 𝓡` is conserved along a solution, whatever the driving
  `R` is.
* `IsSolution.susceptible_eq_mul_exp`: `S(t) = S(0) exp(-(∫₀ᵗ R 𝓡') / N)` for continuous `R`,
  the integrated form of `S' / S = -R 𝓡' / N`.

The final susceptible fraction under an intervention that never raises the reproduction number
above `R₀` is at least the one of the constant-`R₀` epidemic; that comparison is
`final_susceptible_ge_of_reproductionNumber_le` of
`WantedExt.Biology.Epidemiology.SEIRTanhReproductionWanted`.

The source's constrained equilibrium treats the reproduction number as constant and equal to
`Rₜ` from the time `t* + T / 2` on and applies the final-size relation
(`Domains.Biology.Epidemiology.SEIRFinalSize.final_size_lambertW`) with the fractions reached at
that time. It is an approximation of the smooth ansatz, as the source says: at `t* + T / 2` the
ansatz is still at `R₀ - (1 + tanh (1 / 2)) (R₀ - Rₜ) / 2`, above `Rₜ`. It is therefore not
restated here as a theorem about the model.

## References

* K. Linka, M. Peirlinck and E. Kuhl, "The reproduction number of COVID-19 and its correlation
  with public health interventions", Computational Mechanics (2020), Methods ("Epidemiology
  modeling") and Appendix, Eqs. (18)–(22), https://doi.org/10.1007/s00466-020-01880-8.
-/

@[expose] public section

open Real Filter Set
open scoped Topology

namespace Domains.Biology.Epidemiology.SEIRTanhReproduction

/-- **The hyperbolic-tangent reproduction number.** The effective reproduction number
`R(t) = R₀ - (1 + tanh ((t - t*) / T)) / 2 * (R₀ - Rₜ)` of an intervention: it passes from the
pre-intervention value `R₀` to the value `Rₜ` under the intervention, with midpoint the
adaptation time `t*` and duration scale the transition time `T`. The parameters are arbitrary
reals; the epidemiological domain is `0 ≤ Rₜ ≤ R₀` and `T > 0`, and with the convention
`a / 0 = 0` the value at `T = 0` is the midpoint `(R₀ + Rₜ) / 2` at every time.

Source: Linka, Peirlinck and Kuhl (2020), Eq. (21). -/
noncomputable def reproductionNumber (R₀ Rt tStar T t : ℝ) : ℝ :=
  R₀ - (1 + tanh ((t - tStar) / T)) / 2 * (R₀ - Rt)

/-- `(S, E, I, 𝓡)` solves the closed SEIR system driven by the effective reproduction number
`R`, with latency rate `σ`, removal rate `γ` and population size `N`, at all times `t ≥ 0`:
`S' = -R(t) γ S I / N`, `E' = R(t) γ S I / N - σ E`, `I' = σ E - γ I`, `𝓡' = γ I`. Each
compartment has a two-sided derivative at every `t ≥ 0`. This is the closed SEIR model with the
time-varying contact rate `β(t) = R(t) γ`; the constant case is `isSolution_const_iff`. The
parameters are arbitrary reals; with the convention `a / 0 = 0` the quotient by `N` is `0` when
`N = 0`. No initial condition is imposed, and `N` need not equal `S + E + I + 𝓡`; the
epidemiological domain is `R ≥ 0`, `σ, γ, N > 0`, with nonnegative compartments summing to `N`.

Source: Linka, Peirlinck and Kuhl (2020), Eqs. (18)–(20). -/
structure IsSolution (R : ℝ → ℝ) (σ γ N : ℝ) (S E I Rec : ℝ → ℝ) : Prop where
  /-- Susceptibles are infected at rate `R(t) γ S I / N`. -/
  hasDerivAt_susceptible : ∀ t, 0 ≤ t → HasDerivAt S (-(R t * γ * S t * I t / N)) t
  /-- Newly infected individuals enter the latent class, which they leave at rate `σ`. -/
  hasDerivAt_exposed : ∀ t, 0 ≤ t → HasDerivAt E (R t * γ * S t * I t / N - σ * E t) t
  /-- Latent individuals become infectious at rate `σ`; infectives are removed at rate `γ`. -/
  hasDerivAt_infected : ∀ t, 0 ≤ t → HasDerivAt I (σ * E t - γ * I t) t
  /-- Removed individuals accumulate at rate `γ I`. -/
  hasDerivAt_removed : ∀ t, 0 ≤ t → HasDerivAt Rec (γ * I t) t

/-! ### The hyperbolic-tangent ansatz -/

variable {R₀ Rt tStar T : ℝ}

/-- The ansatz, as a function of time. -/
private theorem reproductionNumber_def (R₀ Rt tStar T : ℝ) :
    reproductionNumber R₀ Rt tStar T =
      fun t : ℝ => R₀ - (1 + tanh ((t - tStar) / T)) / 2 * (R₀ - Rt) := rfl

/-- The ansatz is continuous.

Source: derived here, from the ansatz of Linka, Peirlinck and Kuhl (2020), Eq. (21). -/
theorem continuous_reproductionNumber (R₀ Rt tStar T : ℝ) :
    Continuous (reproductionNumber R₀ Rt tStar T) := by
  have htanh : Continuous fun t : ℝ => tanh ((t - tStar) / T) :=
    (Real.contDiff_tanh (n := 0)).continuous.comp (by fun_prop)
  rw [reproductionNumber_def]
  exact continuous_const.sub (((continuous_const.add htanh).div_const 2).mul continuous_const)

/-- **The reproduction number at the adaptation time** is the midpoint of the two values:
`R(t*) = (R₀ + Rₜ) / 2`.

Source: derived here, from the ansatz of Linka, Peirlinck and Kuhl (2020), Eq. (21). -/
theorem reproductionNumber_tStar (R₀ Rt tStar T : ℝ) :
    reproductionNumber R₀ Rt tStar T tStar = (R₀ + Rt) / 2 := by
  simp only [reproductionNumber, sub_self, zero_div, tanh_zero, add_zero]
  ring

/-- **The ansatz starts at the basic reproduction number**: for `T > 0`, `R(t) → R₀` as
`t → -∞`.

Source: derived here, from the ansatz of Linka, Peirlinck and Kuhl (2020), Eq. (21). -/
theorem tendsto_reproductionNumber_atBot (hT : 0 < T) :
    Tendsto (reproductionNumber R₀ Rt tStar T) atBot (𝓝 R₀) := by
  have harg : Tendsto (fun t : ℝ => (t - tStar) / T) atBot atBot :=
    Tendsto.atBot_div_const hT (tendsto_atBot_add_const_right _ (-tStar) tendsto_id)
  have h : Tendsto (fun t : ℝ => tanh ((t - tStar) / T)) atBot (𝓝 (-1)) :=
    Real.tendsto_tanh_atBot.comp harg
  rw [reproductionNumber_def]
  have h1 : Tendsto (fun t : ℝ => (1 + tanh ((t - tStar) / T)) / 2 * (R₀ - Rt)) atBot
      (𝓝 ((1 + -1) / 2 * (R₀ - Rt))) := ((h.const_add 1).div_const 2).mul_const (R₀ - Rt)
  simpa using h1.const_sub R₀

/-- **The ansatz ends at the reproduction number under the interventions**: for `T > 0`,
`R(t) → Rₜ` as `t → +∞`.

Source: derived here, from the ansatz of Linka, Peirlinck and Kuhl (2020), Eq. (21). -/
theorem tendsto_reproductionNumber_atTop (hT : 0 < T) :
    Tendsto (reproductionNumber R₀ Rt tStar T) atTop (𝓝 Rt) := by
  have harg : Tendsto (fun t : ℝ => (t - tStar) / T) atTop atTop :=
    Tendsto.atTop_div_const hT (tendsto_atTop_add_const_right _ (-tStar) tendsto_id)
  have h : Tendsto (fun t : ℝ => tanh ((t - tStar) / T)) atTop (𝓝 1) :=
    Real.tendsto_tanh_atTop.comp harg
  rw [reproductionNumber_def]
  have h1 : Tendsto (fun t : ℝ => (1 + tanh ((t - tStar) / T)) / 2 * (R₀ - Rt)) atTop
      (𝓝 ((1 + 1) / 2 * (R₀ - Rt))) := ((h.const_add 1).div_const 2).mul_const (R₀ - Rt)
  simpa using h1.const_sub R₀

/-- **Derivative of the ansatz.** `R'(t) = -((1 - tanh ((t - t*) / T) ^ 2) / (2 T)) (R₀ - Rₜ)`.
With the convention `a / 0 = 0` this also covers `T = 0`, where the ansatz is constant.

Source: derived here, from the ansatz of Linka, Peirlinck and Kuhl (2020), Eq. (21). -/
theorem hasDerivAt_reproductionNumber (R₀ Rt tStar T t : ℝ) :
    HasDerivAt (reproductionNumber R₀ Rt tStar T)
      (-((1 - tanh ((t - tStar) / T) ^ 2) / (2 * T) * (R₀ - Rt))) t := by
  have harg : HasDerivAt (fun s : ℝ => (s - tStar) / T) (1 / T) t := by
    simpa using ((hasDerivAt_id t).sub_const tStar).div_const T
  have htanh : HasDerivAt (fun s : ℝ => tanh ((s - tStar) / T))
      ((1 - tanh ((t - tStar) / T) ^ 2) * (1 / T)) t := (Real.hasDerivAt_tanh _).comp t harg
  have hmul : HasDerivAt (fun s : ℝ => (1 + tanh ((s - tStar) / T)) / 2 * (R₀ - Rt))
      ((1 - tanh ((t - tStar) / T) ^ 2) * (1 / T) / 2 * (R₀ - Rt)) t :=
    ((htanh.const_add 1).div_const 2).mul_const (R₀ - Rt)
  rw [reproductionNumber_def]
  convert hmul.const_sub R₀ using 1
  ring

/-- **The slope at the adaptation time.** `R'(t*) = -(R₀ - Rₜ) / (2 T)`: the transition time `T`
sets the steepness of the intervention.

Source: derived here, from the ansatz of Linka, Peirlinck and Kuhl (2020), Eq. (21). -/
theorem deriv_reproductionNumber_tStar (R₀ Rt tStar T : ℝ) :
    deriv (reproductionNumber R₀ Rt tStar T) tStar = -((R₀ - Rt) / (2 * T)) := by
  rw [(hasDerivAt_reproductionNumber R₀ Rt tStar T tStar).deriv]
  simp only [sub_self, zero_div, tanh_zero]
  ring

/-- **The ansatz stays between the two reproduction numbers.** For `Rₜ ≤ R₀`,
`R(t) ∈ [Rₜ, R₀]` at every time.

Source: derived here, from the ansatz of Linka, Peirlinck and Kuhl (2020), Eq. (21). -/
theorem reproductionNumber_mem_Icc (h : Rt ≤ R₀) (t : ℝ) :
    reproductionNumber R₀ Rt tStar T t ∈ Icc Rt R₀ := by
  have h1 := Real.neg_one_lt_tanh ((t - tStar) / T)
  have h2 := Real.tanh_lt_one ((t - tStar) / T)
  constructor <;> simp only [reproductionNumber] <;> nlinarith

/-- **The ansatz decreases strictly.** For a transition time `T > 0` and `Rₜ < R₀`, the
reproduction number is a strictly decreasing function of time.

Source: derived here, from the ansatz of Linka, Peirlinck and Kuhl (2020), Eq. (21). -/
theorem strictAnti_reproductionNumber (hT : 0 < T) (h : Rt < R₀) :
    StrictAnti (reproductionNumber R₀ Rt tStar T) := by
  intro a b hab
  have harg : (a - tStar) / T < (b - tStar) / T := by
    have h1 : a - tStar < b - tStar := by linarith
    simpa [div_eq_mul_inv] using mul_lt_mul_of_pos_right h1 (inv_pos.2 hT)
  have := Real.strictMono_tanh harg
  simp only [reproductionNumber]
  nlinarith

/-! ### Solutions -/

variable {R : ℝ → ℝ} {σ γ N : ℝ} {S E I Rec : ℝ → ℝ}

/-- **A constant reproduction number is the closed SEIR model.** Driving the SEIR system by the
constant reproduction number `c` is the same as the closed SEIR model with transmission rate
`c γ`.

Source: derived here, from Linka, Peirlinck and Kuhl (2020), Eqs. (18)–(21), whose contact rate
is the effective reproduction number times the removal rate, `β(t) = R(t) γ`. -/
theorem isSolution_const_iff {c : ℝ} :
    IsSolution (fun _ => c) σ γ N S E I Rec ↔
      MathlibExt.Biology.Epidemiology.SEIR.IsSolution (c * γ) σ γ N S E I Rec :=
  ⟨fun h => ⟨h.hasDerivAt_susceptible, h.hasDerivAt_exposed, h.hasDerivAt_infected,
      h.hasDerivAt_removed⟩,
    fun h => ⟨h.hasDerivAt_susceptible, h.hasDerivAt_exposed, h.hasDerivAt_infected,
      h.hasDerivAt_removed⟩⟩

namespace IsSolution

/-- **Conservation of the population.** Along a solution, `S + E + I + 𝓡` is constant on
`[0, ∞)`, whatever the driving reproduction number is.

Source: derived here: the right-hand sides of the SEIR system of Linka, Peirlinck and Kuhl
(2020), Eqs. (18)–(20), sum to zero. -/
theorem total_eq (h : IsSolution R σ γ N S E I Rec) {t : ℝ} (ht : 0 ≤ t) :
    S t + E t + I t + Rec t = S 0 + E 0 + I 0 + Rec 0 := by
  have hF : ∀ s, 0 ≤ s → HasDerivAt (fun u => S u + E u + I u + Rec u) 0 s := fun s hs => by
    convert (((h.hasDerivAt_susceptible s hs).add (h.hasDerivAt_exposed s hs)).add
      (h.hasDerivAt_infected s hs)).add (h.hasDerivAt_removed s hs) using 1
    ring
  exact constant_of_has_deriv_right_zero (b := t)
    (fun s hs => (hF s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hF s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩

/-- **Susceptibles, integrated form.** For a continuous driving reproduction number,
`S(t) = S(0) exp(-(∫₀ᵗ R 𝓡') / N)` on `[0, ∞)`, where `𝓡' = γ I` is the rate at which
individuals are removed: integrating `S' / S = -R 𝓡' / N`. With the convention `a / 0 = 0` the
exponent is `0` when `N = 0`, and then `S(t) = S(0)`.

Source: derived here, by integrating the first equation of Linka, Peirlinck and Kuhl (2020),
Eqs. (18)–(20), which the source integrates in its Appendix for a constant reproduction
number. -/
theorem susceptible_eq_mul_exp (h : IsSolution R σ γ N S E I Rec) (hR : Continuous R)
    {t : ℝ} (ht : 0 ≤ t) :
    S t = S 0 * exp (-((∫ u in (0 : ℝ)..t, R u * (γ * I u)) / N)) := by
  have hI : ContinuousOn I (Icc 0 t) := fun s hs =>
    (h.hasDerivAt_infected s hs.1).continuousAt.continuousWithinAt
  have hg : ContinuousOn (fun s => -(R s * (γ * I s) / N)) (Icc 0 t) := by fun_prop
  have hkey := MathlibExt.Biology.Epidemiology.SIR.eq_mul_exp_integral_of_hasDerivAt hg
    (u := S) (fun s hs => by
      convert h.hasDerivAt_susceptible s hs.1 using 1
      ring) t ⟨ht, le_rfl⟩
  rw [hkey, intervalIntegral.integral_neg, intervalIntegral.integral_div]

end IsSolution

end Domains.Biology.Epidemiology.SEIRTanhReproduction
