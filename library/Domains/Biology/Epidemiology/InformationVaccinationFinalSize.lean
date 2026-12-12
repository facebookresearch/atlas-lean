/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.DistributedRecoverySIRD
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.Analysis.SpecialFunctions.Log.LogAffineRoot
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Final-size bound under information-driven vaccination with distributed recovery

In the age-independent reduction of the immuno-epidemiological model of Ghosh, Banerjee and
Volpert, `S`, `I`, `R`, `D` are the numbers of susceptible, infected, recovered and dead
individuals, `ρ` is the vaccinated proportion, and the incidence is
`J(t) = β S(t) (1 - ρ(t)) I(t)`. Recovery and death happen at the times `s` after infection with
the kernels `r(s)` and `d(s)`, and the vaccination propensity `P` depends on an information
index `m(I)`:

  `S' = -J`,   `I' = J - ∫₀ᵗ r(t - ζ) J(ζ) dζ - ∫₀ᵗ d(t - ζ) J(ζ) dζ`,
  `R' = ∫₀ᵗ r(t - ζ) J(ζ) dζ`,   `D' = ∫₀ᵗ d(t - ζ) J(ζ) dζ`,   `ρ' = P(m(I)) (1 - ρ)`,

with kernels `r, d ≥ 0` that satisfy `∫_ζ^{t₀} (r + d)(ξ - ζ) dξ ≤ 1` for all `ζ < t₀`.

## Main definitions

* `incidence β S ρ I t`: the incidence `β S(t) (1 - ρ(t)) I(t)`.
* `IsSolution β r d P m S I R D ρ`: `(S, I, R, D, ρ)` solves the system for `t > 0` and is
  continuous from the right at `0`; the kernels are nonnegative and integrable on `[0, ∞)`, with
  `∫_ζ^{t₀} (r + d)(ξ - ζ) dξ ≤ 1` for all `ζ < t₀`.

## Main results

Let `IsSolution β r d P m S I R D ρ` hold with `P` and `m` continuous, `β ≥ 0`, `S(0) ≥ 0`,
`I(0) > 0` and `ρ(0) ≤ 1`, unless stated otherwise.

* `IsSolution.toDistributedRecoverySIRD`: for `S(0) ≥ 0` and `I(0) > 0` only,
  `(S, I, R - R(0), D - D(0))` solves the model of `DistributedRecoverySIRD` in a population of
  size `N = S(0) + I(0)` with transmission rate `β N (1 - ρ(t))`.
* `IsSolution.one_sub_vaccinated_eq`: for `P` and `m` continuous only, and `t ≥ 0`,
  `1 - ρ(t) = (1 - ρ(0)) exp(-∫₀ᵗ P(m(I(ζ))) dζ)`.
* `IsSolution.one_sub_vaccinated_le_exp`: for `P` and `m` continuous, `ρ(0) ≤ 1`, a real `k`
  with `P(m(I(t))) ≥ k` for all `t ≥ 0`, and `t ≥ 0`, `1 - ρ(t) ≤ (1 - ρ(0)) e^{-k t}`.
* `IsSolution.initial_le_infected`: `I(t) ≥ I(0)` for every `t ≥ 0`.
* `IsSolution.exists_tendsto_susceptible`: `S(t)` has a limit `S_f ∈ [0, S(0)]`.
* `IsSolution.integral_incidence_eq`: if `S(t) → S_f`, then `J` is integrable on `(0, ∞)` and
  `∫₀^∞ J = S(0) - S_f`.
* `IsSolution.log_div_eq_integral`: if moreover `β > 0`, `S(0) > 0` and `S_f > 0`, then
  `(1 - ρ) I` is integrable on `(0, ∞)` and `log (S(0) / S_f) = β ∫₀^∞ (1 - ρ) I`.
* `IsSolution.integral_le_of_le_propensity`: if `S(t) → S_f` and `P(m(I(t))) ≥ k > 0` for all
  `t ≥ 0`, then `(1 - ρ) I` is integrable on `(0, ∞)` and
  `∫₀^∞ (1 - ρ) I ≤ (1 - ρ(0)) / k (I(0) + ∫₀^∞ J)`.
* `IsSolution.log_div_le`: under the same hypotheses with `S(0) > 0`, `S_f > 0` and
  `log (S(0) / S_f) ≤ β (1 - ρ(0)) / k (I(0) + S(0) - S_f)`.
* `IsSolution.logAffineRoot_le_div`: if moreover `β > 0` and `ρ(0) < 1`, then with
  `Λ = β (1 - ρ(0)) S(0) / k` and `ι = I(0) / S(0)`, the surviving fraction `x = S_f / S(0)`
  satisfies `x ≥ x* = Real.logAffineRoot Λ (1 + ι)`, the unique zero in `(0, 1)` of
  `-log x - Λ (1 + ι - x)`, and the attack ratio `1 - x` is at most `1 - x*`.
* `logAffineRoot_lt_of_lt`: for `β > 0`, `ρ₀ < 1`, `S₀ > 0`, `I₀ > 0` and `0 < k₁ < k₂`,
  the root `x*` for the minimal propensity `k₁` is smaller than for `k₂`.
* `IsSolution.mul_integral_le_log_div`, `IsSolution.lt_initial`: if `S(t) → S_f`,
  `S(0) > 0` and `P(m(I(t))) ≥ k > 0` for all `t ≥ 0`, then `1 - ρ` is integrable on `(0, ∞)`
  and `β I(0) ∫₀^∞ (1 - ρ) ≤ log (S(0) / S_f)`; if also `β > 0` and `ρ(0) < 1`, then
  `β I(0) ∫₀^∞ (1 - ρ) > 0` and `S_f < S(0)`.

## Conventions

* The equations are asked for `t > 0`, and the five functions to be continuous from the right
  at `0`. The initial values `S(0)`, `I(0)`, `R(0)`, `D(0)`, `ρ(0)` are free; the results state
  what they need of them.
* Lean reads the integral of a non-integrable function as `0`, so the kernels are asked to be
  integrable on `[0, ∞)`, and `P` and `m` to be continuous where the vaccination equation is
  integrated.

## References

* S. Ghosh, M. Banerjee and V. Volpert, *An age-distributed immuno-epidemiological model with
  information-based vaccination decision*, arXiv:2404.00365v1 (2024),
  Section 2.1, (2.2)–(2.5); Section 2.2, condition (2.10); Section 4, the reduced system
  (4.1)–(4.5); Section 4.1, (4.6), (4.7), the final-size estimate (4.12) and (4.13). Published
  as *Mathematics* 14 (2025), 162, doi:10.3390/math14010162.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace Domains.Biology.Epidemiology.InformationVaccinationFinalSize

/-- **Incidence under information-driven vaccination.** For a transmission rate `β`, numbers
`S(t)` of susceptibles and `I(t)` of infectives and a vaccinated proportion `ρ(t)`,
`incidence β S ρ I t = β S(t) (1 - ρ(t)) I(t)`.

Source: S. Ghosh, M. Banerjee and V. Volpert, *An age-distributed immuno-epidemiological model with
information-based vaccination decision*, arXiv:2404.00365v1 (2024), Section 4, system (4.1)–(4.5),
`J(t) = β S(t) (1 - ρ(t)) I(t)` in (4.1). -/
def incidence (β : ℝ) (S ρ I : ℝ → ℝ) (t : ℝ) : ℝ := β * S t * (1 - ρ t) * I t

/-- **Immuno-epidemic model with information-driven vaccination and distributed recovery.**
`IsSolution β r d P m S I R D ρ` states that, at every time `t > 0`, with the incidence
`J(t) = β S(t) (1 - ρ(t)) I(t)` (`incidence`),

`S'(t) = -J(t)`,   `I'(t) = J(t) - ∫₀ᵗ r(t - ζ) J(ζ) dζ - ∫₀ᵗ d(t - ζ) J(ζ) dζ`,
`R'(t) = ∫₀ᵗ r(t - ζ) J(ζ) dζ`,   `D'(t) = ∫₀ᵗ d(t - ζ) J(ζ) dζ`,
`ρ'(t) = P(m(I(t))) (1 - ρ(t))`,

that `S`, `I`, `R`, `D` and `ρ` are continuous from the right at `0`, and that the recovery and
death kernels satisfy `r(s), d(s) ≥ 0` for `s ≥ 0`, are integrable on `[0, ∞)` and satisfy
`∫_ζ^{t₀} (r(ξ - ζ) + d(ξ - ζ)) dξ ≤ 1` for all `ζ < t₀`. Here `S`, `I`, `R`, `D` are the numbers
of susceptible, infected, recovered and dead individuals, `ρ` is the vaccinated proportion,
`m(I)` is the information index and `P(m)` the vaccination propensity.

Source: S. Ghosh, M. Banerjee and V. Volpert, *An age-distributed immuno-epidemiological model with
information-based vaccination decision*, arXiv:2404.00365v1 (2024), Section 4, system (4.1)–(4.5),
and Section 2.2, condition (2.10) on the kernels. -/
structure IsSolution (β : ℝ) (r d P m S I R D ρ : ℝ → ℝ) : Prop where
  /-- The recovery kernel is nonnegative at every time since infection. -/
  recovery_nonneg : ∀ s, 0 ≤ s → 0 ≤ r s
  /-- The death kernel is nonnegative at every time since infection. -/
  death_nonneg : ∀ s, 0 ≤ s → 0 ≤ d s
  /-- The recovery kernel is integrable on `[0, ∞)`. -/
  integrableOn_recovery : IntegrableOn r (Ici 0)
  /-- The death kernel is integrable on `[0, ∞)`. -/
  integrableOn_death : IntegrableOn d (Ici 0)
  /-- At most the whole of a cohort infected at `ζ` has recovered or died by `t₀`. -/
  cohort_le_one : ∀ ζ t₀, ζ < t₀ → ∫ ξ in ζ..t₀, (r (ξ - ζ) + d (ξ - ζ)) ≤ 1
  /-- Unvaccinated susceptibles are infected at the incidence `J`. -/
  hasDerivAt_susceptible : ∀ t, 0 < t → HasDerivAt S (-incidence β S ρ I t) t
  /-- Infected individuals arrive at the incidence and leave by recovery or death. -/
  hasDerivAt_infected : ∀ t, 0 < t → HasDerivAt I (incidence β S ρ I t -
    (∫ ζ in 0..t, r (t - ζ) * incidence β S ρ I ζ) -
      ∫ ζ in 0..t, d (t - ζ) * incidence β S ρ I ζ) t
  /-- Recoveries at time `t` come from the cohorts infected at the times `ζ ≤ t`. -/
  hasDerivAt_recovered : ∀ t, 0 < t →
    HasDerivAt R (∫ ζ in 0..t, r (t - ζ) * incidence β S ρ I ζ) t
  /-- Deaths at time `t` come from the cohorts infected at the times `ζ ≤ t`. -/
  hasDerivAt_dead : ∀ t, 0 < t → HasDerivAt D (∫ ζ in 0..t, d (t - ζ) * incidence β S ρ I ζ) t
  /-- The vaccinated proportion grows at the propensity `P(m(I))` times the unvaccinated part. -/
  hasDerivAt_vaccinated : ∀ t, 0 < t → HasDerivAt ρ (P (m (I t)) * (1 - ρ t)) t
  /-- The susceptibles are continuous from the right at `0`. -/
  continuousWithinAt_susceptible : ContinuousWithinAt S (Ici 0) 0
  /-- The infected individuals are continuous from the right at `0`. -/
  continuousWithinAt_infected : ContinuousWithinAt I (Ici 0) 0
  /-- The recovered individuals are continuous from the right at `0`. -/
  continuousWithinAt_recovered : ContinuousWithinAt R (Ici 0) 0
  /-- The dead are continuous from the right at `0`. -/
  continuousWithinAt_dead : ContinuousWithinAt D (Ici 0) 0
  /-- The vaccinated proportion is continuous from the right at `0`. -/
  continuousWithinAt_vaccinated : ContinuousWithinAt ρ (Ici 0) 0

-- A function continuous on `[0, t]` with derivative `0` on `(0, t)` takes the same value at `t`
-- as at `0`.
private lemma eq_of_hasDerivAt_zero {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : ContinuousOn f (Icc 0 t)) (hf' : ∀ x ∈ Ioo 0 t, HasDerivAt f 0 x) : f t = f 0 := by
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f' := fun _ => 0) ht hf hf'
    intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at this
  linarith

-- A function continuous from the right at `0` and differentiable on `(0, ∞)` is continuous on
-- `[0, ∞)`.
private lemma continuousOn_Ici_of_hasDerivAt {f f' : ℝ → ℝ} (h0 : ContinuousWithinAt f (Ici 0) 0)
    (hf : ∀ t, 0 < t → HasDerivAt f (f' t) t) : ContinuousOn f (Ici 0) := by
  intro t ht
  rcases (mem_Ici.1 ht).eq_or_lt with h | h
  · rw [← h]
    exact h0
  · exact (hf t h).continuousAt.continuousWithinAt

-- A function continuous and nonnegative on `[0, ∞)` whose integrals over `[0, T]` are bounded
-- is integrable on `(0, ∞)`, and its integrals over `[0, T]` tend to its integral.
private lemma integrableOn_Ioi_of_bounded {f : ℝ → ℝ} {M : ℝ} (hf : ContinuousOn f (Ici 0))
    (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t) (hM : ∀ T, 0 ≤ T → ∫ t in 0..T, f t ≤ M) :
    IntegrableOn f (Ioi 0) ∧
      Tendsto (fun T => ∫ t in 0..T, f t) atTop (𝓝 (∫ t in Ioi 0, f t)) := by
  have hint : IntegrableOn f (Ioi 0) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded M 0
      (fun i => (hf.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      tendsto_id ?_
    filter_upwards [eventually_ge_atTop 0] with T hT
    change ∫ t in 0..T, ‖f t‖ ≤ M
    calc ∫ t in 0..T, ‖f t‖ = ∫ t in 0..T, f t :=
          intervalIntegral.integral_congr fun t ht => by
            rw [uIcc_of_le hT] at ht
            exact Real.norm_of_nonneg (hf0 t ht.1)
      _ ≤ M := hM T hT
  exact ⟨hint, intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id⟩

namespace IsSolution

variable {β : ℝ} {r d P m S I R D ρ : ℝ → ℝ}

private lemma continuousOn_susceptible (h : IsSolution β r d P m S I R D ρ) :
    ContinuousOn S (Ici 0) :=
  continuousOn_Ici_of_hasDerivAt h.continuousWithinAt_susceptible h.hasDerivAt_susceptible

private lemma continuousOn_infected (h : IsSolution β r d P m S I R D ρ) :
    ContinuousOn I (Ici 0) :=
  continuousOn_Ici_of_hasDerivAt h.continuousWithinAt_infected h.hasDerivAt_infected

private lemma continuousOn_vaccinated (h : IsSolution β r d P m S I R D ρ) :
    ContinuousOn ρ (Ici 0) :=
  continuousOn_Ici_of_hasDerivAt h.continuousWithinAt_vaccinated h.hasDerivAt_vaccinated

private lemma continuousOn_incidence (h : IsSolution β r d P m S I R D ρ) :
    ContinuousOn (incidence β S ρ I) (Ici 0) :=
  ((continuousOn_const.mul h.continuousOn_susceptible).mul
    (continuousOn_const.sub h.continuousOn_vaccinated)).mul h.continuousOn_infected

private lemma continuousOn_exposure (h : IsSolution β r d P m S I R D ρ) :
    ContinuousOn (fun t => (1 - ρ t) * I t) (Ici 0) :=
  (continuousOn_const.sub h.continuousOn_vaccinated).mul h.continuousOn_infected

-- A kernel integrable on `[0, ∞)` convolved with the incidence is interval integrable.
private lemma intervalIntegrable_kernel (h : IsSolution β r d P m S I R D ρ) {k : ℝ → ℝ}
    (hk : IntegrableOn k (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun ζ => k (t - ζ) * incidence β S ρ I ζ) volume 0 t := by
  have hk' : IntervalIntegrable k volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    exact hk.mono_set Icc_subset_Ici_self
  have hrefl := hk'.symm.comp_sub_left t
  rw [sub_self, sub_zero] at hrefl
  exact hrefl.mul_continuousOn
    (h.continuousOn_incidence.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self))

-- The cohort condition at `ζ = 0` bounds the whole outflow of a cohort.
private lemma integral_kernel_le_one (h : IsSolution β r d P m S I R D ρ) :
    ∫ s in Ici 0, (r s + d s) ≤ 1 := by
  have hi : IntegrableOn (fun s => r s + d s) (Ioi 0) :=
    (h.integrableOn_recovery.add h.integrableOn_death).mono_set Ioi_subset_Ici_self
  rw [integral_Ici_eq_integral_Ioi]
  refine le_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simpa using h.cohort_le_one 0 t ht

/-- **Information-driven vaccination as a time-varying transmission rate.** Let `(S, I, R, D, ρ)`
solve the model (`IsSolution β r d P m S I R D ρ`) with `S(0) ≥ 0` and `I(0) > 0`. Then
`(S, I, R - R(0), D - D(0))` solves the SIRD model with time-distributed recovery and death
rates (`DistributedRecoverySIRD.IsSolution`) in a population of size `N = S(0) + I(0)` with
`I(0)` initial cases, the transmission rate `β N (1 - ρ(t))` and the same kernels: its
incidence `β N (1 - ρ(t)) S(t) I(t) / N` is `J(t)`.

Source: S. Ghosh, M. Banerjee and V. Volpert, *An age-distributed immuno-epidemiological model with
information-based vaccination decision*, arXiv:2404.00365v1 (2024), Section 2.1, (2.2)–(2.5) (the
model with distributed recovery and death rates) and Section 4, (4.1)–(4.4). -/
theorem toDistributedRecoverySIRD (h : IsSolution β r d P m S I R D ρ) (hS₀ : 0 ≤ S 0)
    (hI₀ : 0 < I 0) :
    DistributedRecoverySIRD.IsSolution (S 0 + I 0) (I 0) (fun t => β * (S 0 + I 0) * (1 - ρ t))
      r d S I (fun t => R t - R 0) (fun t => D t - D 0) := by
  have hN : 0 < S 0 + I 0 := by linarith
  have hJ : ∀ t, β * (S 0 + I 0) * (1 - ρ t) * S t * I t / (S 0 + I 0) =
      incidence β S ρ I t := by
    intro t
    unfold incidence
    field_simp
  refine ⟨hN, hI₀, h.recovery_nonneg, h.death_nonneg, h.integrableOn_recovery,
    h.integrableOn_death, h.integral_kernel_le_one, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_, fun t ht => ?_, h.continuousWithinAt_susceptible,
    h.continuousWithinAt_infected, h.continuousWithinAt_recovered.sub continuousWithinAt_const,
    h.continuousWithinAt_dead.sub continuousWithinAt_const, by ring, rfl, sub_self _,
    sub_self _⟩
  · convert h.hasDerivAt_susceptible t ht using 2
    exact hJ t
  · have hsplit : ∫ η in 0..t, (r (t - η) + d (t - η)) *
        (β * (S 0 + I 0) * (1 - ρ η) * S η * I η / (S 0 + I 0)) =
        (∫ ζ in 0..t, r (t - ζ) * incidence β S ρ I ζ) +
          ∫ ζ in 0..t, d (t - ζ) * incidence β S ρ I ζ := by
      rw [← intervalIntegral.integral_add (h.intervalIntegrable_kernel h.integrableOn_recovery
        ht.le) (h.intervalIntegrable_kernel h.integrableOn_death ht.le)]
      refine intervalIntegral.integral_congr fun η _ => ?_
      simp only [hJ]
      ring
    convert h.hasDerivAt_infected t ht using 1
    rw [hsplit, hJ]
    ring
  · convert (h.hasDerivAt_recovered t ht).sub_const (R 0) using 1
    refine intervalIntegral.integral_congr fun η _ => ?_
    simp only [hJ]
  · convert (h.hasDerivAt_dead t ht).sub_const (D 0) using 1
    refine intervalIntegral.integral_congr fun η _ => ?_
    simp only [hJ]

/-- **Vaccination under information: the unvaccinated proportion.** Let `(S, I, R, D, ρ)` solve
the model (`IsSolution β r d P m S I R D ρ`) with a vaccination propensity `P` and an
information index `m` that are continuous. Then, for every `t ≥ 0`,
`1 - ρ(t) = (1 - ρ(0)) exp(-∫₀ᵗ P(m(I(ζ))) dζ)`.

Source: S. Ghosh, M. Banerjee and V. Volpert, *An age-distributed immuno-epidemiological model with
information-based vaccination decision*, arXiv:2404.00365v1 (2024), Section 4.1, the integral of
(4.5) from `0` to `t`. -/
theorem one_sub_vaccinated_eq (h : IsSolution β r d P m S I R D ρ) (hP : Continuous P)
    (hm : Continuous m) {t : ℝ} (ht : 0 ≤ t) :
    1 - ρ t = (1 - ρ 0) * Real.exp (-∫ ζ in 0..t, P (m (I ζ))) := by
  have hg : ContinuousOn (fun s => P (m (I s))) (Ici 0) :=
    (hP.comp hm).comp_continuousOn h.continuousOn_infected
  have hK : ∀ x, 0 < x →
      HasDerivAt (fun u => ∫ s in 0..u, P (m (I s))) (P (m (I x))) x := by
    intro x hx
    exact intervalIntegral.integral_hasDerivAt_right
      ((hg.mono (by rw [uIcc_of_le hx.le]; exact Icc_subset_Ici_self)).intervalIntegrable)
      ((hg.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi x hx)
      (hg.continuousAt (Ici_mem_nhds hx))
  have hKc : ContinuousOn (fun u => ∫ s in 0..u, P (m (I s))) (Icc 0 t) := by
    have := intervalIntegral.continuousOn_primitive_interval
      (μ := volume) (a := 0) (b := t) (f := fun s => P (m (I s)))
      ((hg.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).integrableOn_compact
        isCompact_uIcc)
    rwa [uIcc_of_le ht] at this
  have hconst := eq_of_hasDerivAt_zero
    (f := fun u => (1 - ρ u) * Real.exp (∫ s in 0..u, P (m (I s)))) ht
    (((continuousOn_const.sub h.continuousOn_vaccinated).mono Icc_subset_Ici_self).mul
      (Real.continuous_exp.comp_continuousOn hKc))
    (fun x hx => by
      convert ((h.hasDerivAt_vaccinated x hx.1).const_sub 1).mul (hK x hx.1).exp using 1
      ring)
  simp only [intervalIntegral.integral_same, Real.exp_zero, mul_one] at hconst
  rw [Real.exp_neg, ← hconst, mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]

private lemma one_sub_vaccinated_nonneg (h : IsSolution β r d P m S I R D ρ) (hP : Continuous P)
    (hm : Continuous m) (hρ₀ : ρ 0 ≤ 1) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ 1 - ρ t := by
  rw [h.one_sub_vaccinated_eq hP hm ht]
  exact mul_nonneg (sub_nonneg.2 hρ₀) (Real.exp_pos _).le

/-- **Exponential decay of the unvaccinated proportion.** Let `(S, I, R, D, ρ)` solve the model
(`IsSolution β r d P m S I R D ρ`) with `P` and `m` continuous and `ρ(0) ≤ 1`, and let `k` be a
real number with `P(m(I(t))) ≥ k` for every `t ≥ 0`. Then `1 - ρ(t) ≤ (1 - ρ(0)) e^{-k t}` for
every `t ≥ 0`.

Source: S. Ghosh, M. Banerjee and V. Volpert, *An age-distributed immuno-epidemiological model with
information-based vaccination decision*, arXiv:2404.00365v1 (2024), Section 4.1, the bound
`1 - ρ(t) ≤ (1 - ρ_0) e^{-kt}` under `P(m(I(ζ))) ≥ k`. -/
theorem one_sub_vaccinated_le_exp (h : IsSolution β r d P m S I R D ρ) (hP : Continuous P)
    (hm : Continuous m) (hρ₀ : ρ 0 ≤ 1) {k : ℝ} (hk : ∀ t, 0 ≤ t → k ≤ P (m (I t))) {t : ℝ}
    (ht : 0 ≤ t) : 1 - ρ t ≤ (1 - ρ 0) * Real.exp (-(k * t)) := by
  rw [h.one_sub_vaccinated_eq hP hm ht]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (sub_nonneg.2 hρ₀)
  have hg : ContinuousOn (fun s => P (m (I s))) (Ici 0) :=
    (hP.comp hm).comp_continuousOn h.continuousOn_infected
  have := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => k) ht
    intervalIntegrable_const
    ((hg.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable)
    (fun x hx => hk x hx.1)
  simpa [mul_comm] using this

private lemma susceptible_eq_mul_exp (h : IsSolution β r d P m S I R D ρ) (hS₀ : 0 ≤ S 0)
    (hI₀ : 0 < I 0) {t : ℝ} (ht : 0 ≤ t) :
    S t = S 0 * Real.exp (-(β * ∫ ζ in 0..t, (1 - ρ ζ) * I ζ)) := by
  have hN : 0 < S 0 + I 0 := by linarith
  rw [(h.toDistributedRecoverySIRD hS₀ hI₀).susceptible_eq_mul_exp
    (continuousOn_const.mul (continuousOn_const.sub h.continuousOn_vaccinated)) ht,
    ← intervalIntegral.integral_const_mul]
  congr 3
  refine intervalIntegral.integral_congr fun η _ => ?_
  field_simp

private lemma susceptible_eq_sub_integral (h : IsSolution β r d P m S I R D ρ) (hS₀ : 0 ≤ S 0)
    (hI₀ : 0 < I 0) {t : ℝ} (ht : 0 ≤ t) : S t = S 0 - ∫ ζ in 0..t, incidence β S ρ I ζ := by
  have hN : 0 < S 0 + I 0 := by linarith
  rw [(h.toDistributedRecoverySIRD hS₀ hI₀).susceptible_eq_sub_integral
    (continuousOn_const.mul (continuousOn_const.sub h.continuousOn_vaccinated)) ht]
  congr 1
  refine intervalIntegral.integral_congr fun η _ => ?_
  simp only [incidence]
  field_simp

/-- **The initial infectives stay infected.** Let `(S, I, R, D, ρ)` solve the model
(`IsSolution β r d P m S I R D ρ`) with `P` and `m` continuous, `β ≥ 0`, `S(0) ≥ 0`, `I(0) > 0`
and `ρ(0) ≤ 1`. Then `I(t) ≥ I(0)` for every `t ≥ 0`: the recovery and death terms act only on
the cohorts infected after time `0`.

Source: S. Ghosh, M. Banerjee and V. Volpert, *An age-distributed immuno-epidemiological model with
information-based vaccination decision*, arXiv:2404.00365v1 (2024), Section 3.2, Lemma 1 and its
proof (the cohort bound under (2.10)), for the reduced system (4.1)–(4.5) of Section 4. -/
theorem initial_le_infected (h : IsSolution β r d P m S I R D ρ) (hP : Continuous P)
    (hm : Continuous m) (hβ : 0 ≤ β) (hS₀ : 0 ≤ S 0) (hI₀ : 0 < I 0) (hρ₀ : ρ 0 ≤ 1) {t : ℝ}
    (ht : 0 ≤ t) : I 0 ≤ I t := by
  have hN : 0 < S 0 + I 0 := by linarith
  exact (h.toDistributedRecoverySIRD hS₀ hI₀).initial_le_infected
    (continuousOn_const.mul (continuousOn_const.sub h.continuousOn_vaccinated))
    (fun s hs => mul_nonneg (mul_nonneg hβ hN.le) (h.one_sub_vaccinated_nonneg hP hm hρ₀ hs))
    (by linarith) ht

private lemma susceptible_nonneg (h : IsSolution β r d P m S I R D ρ) (hS₀ : 0 ≤ S 0)
    (hI₀ : 0 < I 0) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ S t := by
  rw [h.susceptible_eq_mul_exp hS₀ hI₀ ht]
  exact mul_nonneg hS₀ (Real.exp_pos _).le

private lemma incidence_nonneg (h : IsSolution β r d P m S I R D ρ) (hP : Continuous P)
    (hm : Continuous m) (hβ : 0 ≤ β) (hS₀ : 0 ≤ S 0) (hI₀ : 0 < I 0) (hρ₀ : ρ 0 ≤ 1) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ incidence β S ρ I t :=
  mul_nonneg (mul_nonneg (mul_nonneg hβ (h.susceptible_nonneg hS₀ hI₀ ht))
    (h.one_sub_vaccinated_nonneg hP hm hρ₀ ht))
    (hI₀.le.trans (h.initial_le_infected hP hm hβ hS₀ hI₀ hρ₀ ht))

private lemma antitoneOn_susceptible (h : IsSolution β r d P m S I R D ρ) (hP : Continuous P)
    (hm : Continuous m) (hβ : 0 ≤ β) (hS₀ : 0 ≤ S 0) (hI₀ : 0 < I 0) (hρ₀ : ρ 0 ≤ 1) :
    AntitoneOn S (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => -incidence β S ρ I t)
    (convex_Ici 0) h.continuousOn_susceptible (fun x hx => ?_) (fun x hx => ?_)
  · rw [interior_Ici] at hx ⊢
    exact (h.hasDerivAt_susceptible x hx).hasDerivWithinAt
  · rw [interior_Ici] at hx
    exact neg_nonpos.2 (h.incidence_nonneg hP hm hβ hS₀ hI₀ hρ₀ (le_of_lt hx))

/-- **The susceptibles have a final size.** Let `(S, I, R, D, ρ)` solve the model
(`IsSolution β r d P m S I R D ρ`) with `P` and `m` continuous, `β ≥ 0`, `S(0) ≥ 0`, `I(0) > 0`
and `ρ(0) ≤ 1`. Then `S(t)` tends to a limit `S_f` as `t → ∞`, with `0 ≤ S_f ≤ S(0)`.

Source: S. Ghosh, M. Banerjee and V. Volpert, *An age-distributed immuno-epidemiological model with
information-based vaccination decision*, arXiv:2404.00365v1 (2024), Section 4.1, `S_f = lim S(t)`
before (4.6). -/
theorem exists_tendsto_susceptible (h : IsSolution β r d P m S I R D ρ) (hP : Continuous P)
    (hm : Continuous m) (hβ : 0 ≤ β) (hS₀ : 0 ≤ S 0) (hI₀ : 0 < I 0) (hρ₀ : ρ 0 ≤ 1) :
    ∃ Sf, Tendsto S atTop (𝓝 Sf) ∧ 0 ≤ Sf ∧ Sf ≤ S 0 := by
  have hanti := h.antitoneOn_susceptible hP hm hβ hS₀ hI₀ hρ₀
  have hg : Antitone fun t => S (max t 0) := fun a b hab =>
    hanti (mem_Ici.2 (le_max_right _ _)) (mem_Ici.2 (le_max_right _ _)) (max_le_max hab le_rfl)
  have hbdd : BddBelow (range fun t => S (max t 0)) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact h.susceptible_nonneg hS₀ hI₀ (le_max_right _ _)⟩
  have hlim : Tendsto S atTop (𝓝 (⨅ t, S (max t 0))) := by
    refine (tendsto_atTop_ciInf hg hbdd).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp only [max_eq_left ht]
  refine ⟨_, hlim, ?_, ?_⟩
  · refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact h.susceptible_nonneg hS₀ hI₀ ht
  · exact le_of_tendsto hlim (by
      filter_upwards [eventually_ge_atTop 0] with t ht
      exact hanti self_mem_Ici (mem_Ici.2 ht) ht)

private lemma final_le (h : IsSolution β r d P m S I R D ρ) (hP : Continuous P)
    (hm : Continuous m) (hβ : 0 ≤ β) (hS₀ : 0 ≤ S 0) (hI₀ : 0 < I 0) (hρ₀ : ρ 0 ≤ 1) {Sf : ℝ}
    (hSf : Tendsto S atTop (𝓝 Sf)) {T : ℝ} (hT : 0 ≤ T) : Sf ≤ S T := by
  have hanti := h.antitoneOn_susceptible hP hm hβ hS₀ hI₀ hρ₀
  refine le_of_tendsto hSf ?_
  filter_upwards [eventually_ge_atTop T] with t ht
  exact hanti (mem_Ici.2 hT) (mem_Ici.2 (hT.trans ht)) ht

/-- **New infections exhaust the susceptibles lost.** Let `(S, I, R, D, ρ)` solve the model
(`IsSolution β r d P m S I R D ρ`) with `P` and `m` continuous, `β ≥ 0`, `S(0) ≥ 0`, `I(0) > 0`
and `ρ(0) ≤ 1`, and let `S(t) → S_f` as `t → ∞`. Then the incidence `J` is integrable on
`(0, ∞)` and `∫₀^∞ J = S(0) - S_f`.

Source: S. Ghosh, M. Banerjee and V. Volpert, *An age-distributed immuno-epidemiological model with
information-based vaccination decision*, arXiv:2404.00365v1 (2024), Section 4.1, (4.6). -/
theorem integral_incidence_eq (h : IsSolution β r d P m S I R D ρ) (hP : Continuous P)
    (hm : Continuous m) (hβ : 0 ≤ β) (hS₀ : 0 ≤ S 0) (hI₀ : 0 < I 0) (hρ₀ : ρ 0 ≤ 1) {Sf : ℝ}
    (hSf : Tendsto S atTop (𝓝 Sf)) :
    IntegrableOn (incidence β S ρ I) (Ioi 0) ∧ ∫ t in Ioi 0, incidence β S ρ I t = S 0 - Sf := by
  have hbound : ∀ T, 0 ≤ T → ∫ t in 0..T, incidence β S ρ I t ≤ S 0 := fun T hT => by
    have h1 := h.susceptible_eq_sub_integral hS₀ hI₀ hT
    have h2 := h.susceptible_nonneg hS₀ hI₀ hT
    linarith
  obtain ⟨hint, hlim⟩ := integrableOn_Ioi_of_bounded h.continuousOn_incidence
    (fun t ht => h.incidence_nonneg hP hm hβ hS₀ hI₀ hρ₀ ht) hbound
  refine ⟨hint, tendsto_nhds_unique hlim ?_⟩
  refine (tendsto_const_nhds.sub hSf).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  rw [h.susceptible_eq_sub_integral hS₀ hI₀ hT]
  ring

-- With `(1 - ρ) I` integrable on `(0, ∞)`, the final size is `S(0) exp(-β ∫₀^∞ (1 - ρ) I)`.
private lemma final_eq_mul_exp (h : IsSolution β r d P m S I R D ρ) (hS₀ : 0 ≤ S 0)
    (hI₀ : 0 < I 0) {Sf : ℝ} (hSf : Tendsto S atTop (𝓝 Sf))
    (hint : IntegrableOn (fun t => (1 - ρ t) * I t) (Ioi 0)) :
    Sf = S 0 * Real.exp (-(β * ∫ t in Ioi 0, (1 - ρ t) * I t)) := by
  have hlim := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have h2 := ((Real.continuous_exp.tendsto _).comp (hlim.const_mul β).neg).const_mul (S 0)
  refine tendsto_nhds_unique hSf (h2.congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with T hT
  rw [h.susceptible_eq_mul_exp hS₀ hI₀ hT]
  rfl

-- `log (S(0) / S_f) = β ∫₀^∞ (1 - ρ) I` once `(1 - ρ) I` is integrable on `(0, ∞)`.
private lemma log_div_eq_of_integrable (h : IsSolution β r d P m S I R D ρ) (hS₀ : 0 < S 0)
    (hI₀ : 0 < I 0) {Sf : ℝ} (hSf : Tendsto S atTop (𝓝 Sf))
    (hint : IntegrableOn (fun t => (1 - ρ t) * I t) (Ioi 0)) :
    Real.log (S 0 / Sf) = β * ∫ t in Ioi 0, (1 - ρ t) * I t := by
  rw [h.final_eq_mul_exp hS₀.le hI₀ hSf hint,
    Real.log_div hS₀.ne' (mul_pos hS₀ (Real.exp_pos _)).ne',
    Real.log_mul hS₀.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

private lemma exposure_nonneg (h : IsSolution β r d P m S I R D ρ) (hP : Continuous P)
    (hm : Continuous m) (hβ : 0 ≤ β) (hS₀ : 0 ≤ S 0) (hI₀ : 0 < I 0) (hρ₀ : ρ 0 ≤ 1) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ (1 - ρ t) * I t :=
  mul_nonneg (h.one_sub_vaccinated_nonneg hP hm hρ₀ ht)
    (hI₀.le.trans (h.initial_le_infected hP hm hβ hS₀ hI₀ hρ₀ ht))

/-- **The final-size relation.** Let `(S, I, R, D, ρ)` solve the model
(`IsSolution β r d P m S I R D ρ`) with `P` and `m` continuous, `β > 0`, `S(0) > 0`, `I(0) > 0`
and `ρ(0) ≤ 1`, and let `S(t) → S_f` as `t → ∞` with `S_f > 0`. Then `(1 - ρ) I` is integrable
on `(0, ∞)` and `log (S(0) / S_f) = β ∫₀^∞ (1 - ρ(t)) I(t) dt`.

Source: S. Ghosh, M. Banerjee and V. Volpert, *An age-distributed immuno-epidemiological model with
information-based vaccination decision*, arXiv:2404.00365v1 (2024), Section 4.1, (4.7). -/
theorem log_div_eq_integral (h : IsSolution β r d P m S I R D ρ) (hP : Continuous P)
    (hm : Continuous m) (hβ : 0 < β) (hS₀ : 0 < S 0) (hI₀ : 0 < I 0) (hρ₀ : ρ 0 ≤ 1) {Sf : ℝ}
    (hSf : Tendsto S atTop (𝓝 Sf)) (hSf0 : 0 < Sf) :
    IntegrableOn (fun t => (1 - ρ t) * I t) (Ioi 0) ∧
      Real.log (S 0 / Sf) = β * ∫ t in Ioi 0, (1 - ρ t) * I t := by
  have hb : ∀ T, 0 ≤ T →
      ∫ t in 0..T, (1 - ρ t) * I t ≤ (Real.log (S 0) - Real.log Sf) / β := by
    intro T hT
    have hlogT : Real.log (S T) = Real.log (S 0) - β * ∫ t in 0..T, (1 - ρ t) * I t := by
      rw [h.susceptible_eq_mul_exp hS₀.le hI₀ hT, Real.log_mul hS₀.ne' (Real.exp_pos _).ne',
        Real.log_exp]
      ring
    have hfl : Real.log Sf ≤ Real.log (S T) :=
      Real.log_le_log hSf0 (h.final_le hP hm hβ.le hS₀.le hI₀ hρ₀ hSf hT)
    rw [le_div_iff₀ hβ]
    linarith
  obtain ⟨hint, -⟩ := integrableOn_Ioi_of_bounded h.continuousOn_exposure
    (fun t ht => h.exposure_nonneg hP hm hβ.le hS₀.le hI₀ hρ₀ ht) hb
  exact ⟨hint, h.log_div_eq_of_integrable hS₀ hI₀ hSf hint⟩

-- The cohort balance on `[0, T]`: `((1 - ρ) I)' ≤ -k (1 - ρ) I + (1 - ρ(0)) J` integrated.
private lemma mul_integral_le (h : IsSolution β r d P m S I R D ρ) (hP : Continuous P)
    (hm : Continuous m) (hβ : 0 ≤ β) (hS₀ : 0 ≤ S 0) (hI₀ : 0 < I 0) (hρ₀ : ρ 0 ≤ 1) {k : ℝ}
    (hk0 : 0 ≤ k) (hk : ∀ t, 0 ≤ t → k ≤ P (m (I t))) {T : ℝ} (hT : 0 ≤ T) :
    k * ∫ t in 0..T, (1 - ρ t) * I t ≤ (1 - ρ 0) * (I 0 + ∫ t in 0..T, incidence β S ρ I t) := by
  have hu0 : ∀ t, 0 ≤ t → 0 ≤ 1 - ρ t := fun t ht => h.one_sub_vaccinated_nonneg hP hm hρ₀ ht
  have hule : ∀ t, 0 ≤ t → 1 - ρ t ≤ 1 - ρ 0 := fun t ht => by
    have h1 := h.one_sub_vaccinated_le_exp hP hm hρ₀ hk ht
    have h2 : Real.exp (-(k * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    nlinarith [sub_nonneg.2 hρ₀]
  have hI : ∀ t, 0 ≤ t → I 0 ≤ I t := fun t ht => h.initial_le_infected hP hm hβ hS₀ hI₀ hρ₀ ht
  have hJ0 : ∀ t, 0 ≤ t → 0 ≤ incidence β S ρ I t :=
    fun t ht => h.incidence_nonneg hP hm hβ hS₀ hI₀ hρ₀ ht
  have hL : ∀ q : ℝ → ℝ, (∀ s, 0 ≤ s → 0 ≤ q s) → ∀ x, 0 ≤ x →
      0 ≤ ∫ ζ in 0..x, q (x - ζ) * incidence β S ρ I ζ := fun q hq x hx =>
    intervalIntegral.integral_nonneg hx fun ζ hζ =>
      mul_nonneg (hq _ (sub_nonneg.2 hζ.2)) (hJ0 ζ hζ.1)
  have hfc : ContinuousOn (fun t => (1 - ρ t) * I t) (Icc 0 T) :=
    h.continuousOn_exposure.mono Icc_subset_Ici_self
  have hJc : ContinuousOn (incidence β S ρ I) (Icc 0 T) :=
    h.continuousOn_incidence.mono Icc_subset_Ici_self
  have hφc : ContinuousOn
      (fun t => -k * ((1 - ρ t) * I t) + (1 - ρ 0) * incidence β S ρ I t) (Icc 0 T) :=
    (continuousOn_const.mul hfc).add (continuousOn_const.mul hJc)
  have key := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    (g := fun t => (1 - ρ t) * I t)
    (g' := fun x => -(P (m (I x)) * (1 - ρ x)) * I x + (1 - ρ x) * (incidence β S ρ I x -
      (∫ ζ in 0..x, r (x - ζ) * incidence β S ρ I ζ) -
        ∫ ζ in 0..x, d (x - ζ) * incidence β S ρ I ζ))
    (φ := fun t => -k * ((1 - ρ t) * I t) + (1 - ρ 0) * incidence β S ρ I t) hT hfc
    (fun x hx => (((h.hasDerivAt_vaccinated x hx.1).const_sub 1).mul
      (h.hasDerivAt_infected x hx.1)).hasDerivWithinAt)
    hφc.integrableOn_Icc (fun x hx => by
      have hx0 : 0 ≤ x := hx.1.le
      have e1 := mul_nonneg (sub_nonneg.2 (hk x hx0)) (mul_nonneg (hu0 x hx0)
        (hI₀.le.trans (hI x hx0)))
      have e2 := mul_nonneg (hu0 x hx0) (add_nonneg (hL r h.recovery_nonneg x hx0)
        (hL d h.death_nonneg x hx0))
      have e3 := mul_nonneg (sub_nonneg.2 (hule x hx0)) (hJ0 x hx0)
      nlinarith)
  have hi1 : IntervalIntegrable (fun t => -k * ((1 - ρ t) * I t)) volume 0 T :=
    (continuousOn_const.mul hfc).intervalIntegrable_of_Icc hT
  have hi2 : IntervalIntegrable (fun t => (1 - ρ 0) * incidence β S ρ I t) volume 0 T :=
    (continuousOn_const.mul hJc).intervalIntegrable_of_Icc hT
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at key
  have hfT : 0 ≤ (1 - ρ T) * I T := mul_nonneg (hu0 T hT) (hI₀.le.trans (hI T hT))
  nlinarith

/-- **Exposure bound under a minimal vaccination propensity.** Let `(S, I, R, D, ρ)` solve the
model (`IsSolution β r d P m S I R D ρ`) with `P` and `m` continuous, `β ≥ 0`, `S(0) ≥ 0`,
`I(0) > 0` and `ρ(0) ≤ 1`, let `S(t) → S_f` as `t → ∞`, and let `k > 0` with `P(m(I(t))) ≥ k` for
every `t ≥ 0`. Then `(1 - ρ) I` is integrable on `(0, ∞)` and
`∫₀^∞ (1 - ρ(t)) I(t) dt ≤ (1 - ρ(0)) / k (I(0) + ∫₀^∞ J)`.

Source: S. Ghosh, M. Banerjee and V. Volpert, *An age-distributed immuno-epidemiological model with
information-based vaccination decision*, arXiv:2404.00365v1 (2024), Section 4.1, the bound of
`∫₀^∞ (1 - ρ(t)) I(t) dt` before (4.12). -/
theorem integral_le_of_le_propensity (h : IsSolution β r d P m S I R D ρ) (hP : Continuous P)
    (hm : Continuous m) (hβ : 0 ≤ β) (hS₀ : 0 ≤ S 0) (hI₀ : 0 < I 0) (hρ₀ : ρ 0 ≤ 1) {k : ℝ}
    (hk0 : 0 < k) (hk : ∀ t, 0 ≤ t → k ≤ P (m (I t))) {Sf : ℝ} (hSf : Tendsto S atTop (𝓝 Sf)) :
    IntegrableOn (fun t => (1 - ρ t) * I t) (Ioi 0) ∧
      ∫ t in Ioi 0, (1 - ρ t) * I t ≤
        (1 - ρ 0) / k * (I 0 + ∫ t in Ioi 0, incidence β S ρ I t) := by
  obtain ⟨-, hJint⟩ := h.integral_incidence_eq hP hm hβ hS₀ hI₀ hρ₀ hSf
  have hb : ∀ T, 0 ≤ T →
      ∫ t in 0..T, (1 - ρ t) * I t ≤ (1 - ρ 0) / k * (I 0 + (S 0 - Sf)) := by
    intro T hT
    have h1 := h.mul_integral_le hP hm hβ hS₀ hI₀ hρ₀ hk0.le hk hT
    have h2 : ∫ t in 0..T, incidence β S ρ I t ≤ S 0 - Sf := by
      have := h.susceptible_eq_sub_integral hS₀ hI₀ hT
      have := h.final_le hP hm hβ hS₀ hI₀ hρ₀ hSf hT
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hk0]
    nlinarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hρ₀)]
  obtain ⟨hint, hlim⟩ := integrableOn_Ioi_of_bounded h.continuousOn_exposure
    (fun t ht => h.exposure_nonneg hP hm hβ hS₀ hI₀ hρ₀ ht) hb
  refine ⟨hint, ?_⟩
  rw [hJint]
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop 0] with T hT using hb T hT

/-- **Final-size bound under information-driven vaccination.** Let `(S, I, R, D, ρ)` solve the
model (`IsSolution β r d P m S I R D ρ`) with `P` and `m` continuous, `β ≥ 0`, `S(0) > 0`,
`I(0) > 0` and `ρ(0) ≤ 1`, let `S(t) → S_f` as `t → ∞`, and let `k > 0` with `P(m(I(t))) ≥ k` for
every `t ≥ 0`. Then `S_f > 0` and
`log (S(0) / S_f) ≤ β (1 - ρ(0)) / k (I(0) + S(0) - S_f)`.

Source: S. Ghosh, M. Banerjee and V. Volpert, *An age-distributed immuno-epidemiological model with
information-based vaccination decision*, arXiv:2404.00365v1 (2024), Section 4.1, the final-size
estimate (4.12). -/
theorem log_div_le (h : IsSolution β r d P m S I R D ρ) (hP : Continuous P) (hm : Continuous m)
    (hβ : 0 ≤ β) (hS₀ : 0 < S 0) (hI₀ : 0 < I 0) (hρ₀ : ρ 0 ≤ 1) {k : ℝ} (hk0 : 0 < k)
    (hk : ∀ t, 0 ≤ t → k ≤ P (m (I t))) {Sf : ℝ} (hSf : Tendsto S atTop (𝓝 Sf)) :
    0 < Sf ∧ Real.log (S 0 / Sf) ≤ β * (1 - ρ 0) / k * (I 0 + S 0 - Sf) := by
  obtain ⟨hint, hle⟩ := h.integral_le_of_le_propensity hP hm hβ hS₀.le hI₀ hρ₀ hk0 hk hSf
  obtain ⟨-, hJint⟩ := h.integral_incidence_eq hP hm hβ hS₀.le hI₀ hρ₀ hSf
  have hfin := h.final_eq_mul_exp hS₀.le hI₀ hSf hint
  refine ⟨by rw [hfin]; exact mul_pos hS₀ (Real.exp_pos _), ?_⟩
  rw [h.log_div_eq_of_integrable hS₀ hI₀ hSf hint]
  rw [hJint] at hle
  calc β * ∫ t in Ioi 0, (1 - ρ t) * I t ≤ β * ((1 - ρ 0) / k * (I 0 + (S 0 - Sf))) :=
        mul_le_mul_of_nonneg_left hle hβ
    _ = β * (1 - ρ 0) / k * (I 0 + S 0 - Sf) := by ring

/-- **The surviving fraction is at least the root `x*`.** Let `(S, I, R, D, ρ)` solve the model
(`IsSolution β r d P m S I R D ρ`) with `P` and `m` continuous, `β > 0`, `S(0) > 0`, `I(0) > 0`
and `ρ(0) < 1`, let `S(t) → S_f` as `t → ∞`, and let `k > 0` with `P(m(I(t))) ≥ k` for every
`t ≥ 0`. With `Λ = β (1 - ρ(0)) S(0) / k`, `ι = I(0) / S(0)` and
`x* = Real.logAffineRoot Λ (1 + ι)`, the unique zero in `(0, 1)` of `x ↦ -log x - Λ (1 + ι - x)`,
the surviving fraction satisfies `S_f / S(0) ≥ x*`, so the attack ratio `1 - S_f / S(0)` is at
most `1 - x*`.

Source: S. Ghosh, M. Banerjee and V. Volpert, *An age-distributed immuno-epidemiological model with
information-based vaccination decision*, arXiv:2404.00365v1 (2024), Section 4.1, the final-size
estimate (4.12) with `x = S_f / S_0` and `Λ = β (1 - ρ_0) S_0 / k`, and the root `x*` after
(4.13). -/
theorem logAffineRoot_le_div (h : IsSolution β r d P m S I R D ρ) (hP : Continuous P)
    (hm : Continuous m) (hβ : 0 < β) (hS₀ : 0 < S 0) (hI₀ : 0 < I 0) (hρ₀ : ρ 0 < 1) {k : ℝ}
    (hk0 : 0 < k) (hk : ∀ t, 0 ≤ t → k ≤ P (m (I t))) {Sf : ℝ} (hSf : Tendsto S atTop (𝓝 Sf)) :
    Real.logAffineRoot (β * (1 - ρ 0) * S 0 / k) (1 + I 0 / S 0) ≤ Sf / S 0 ∧
      1 - Sf / S 0 ≤ 1 - Real.logAffineRoot (β * (1 - ρ 0) * S 0 / k) (1 + I 0 / S 0) := by
  obtain ⟨hpos, hlog⟩ := h.log_div_le hP hm hβ.le hS₀ hI₀ hρ₀.le hk0 hk hSf
  have hΛ : 0 < β * (1 - ρ 0) * S 0 / k :=
    div_pos (mul_pos (mul_pos hβ (sub_pos.2 hρ₀)) hS₀) hk0
  have hc : 1 < 1 + I 0 / S 0 := by
    have := div_pos hI₀ hS₀
    linarith
  have hgap : Real.logAffineGap (β * (1 - ρ 0) * S 0 / k) (1 + I 0 / S 0) (Sf / S 0) ≤ 0 := by
    have heq : Real.logAffineGap (β * (1 - ρ 0) * S 0 / k) (1 + I 0 / S 0) (Sf / S 0) =
        Real.log (S 0 / Sf) - β * (1 - ρ 0) / k * (I 0 + S 0 - Sf) := by
      unfold Real.logAffineGap
      rw [Real.log_div hpos.ne' hS₀.ne', Real.log_div hS₀.ne' hpos.ne']
      field_simp
      ring
    rw [heq]
    linarith
  have hroot := Real.logAffineRoot_le_of_logAffineGap_nonpos hΛ hc (div_pos hpos hS₀) hgap
  exact ⟨hroot, by linarith⟩

/-- **Lower bound on the final size from the initial infectives.** Let `(S, I, R, D, ρ)` solve the
model (`IsSolution β r d P m S I R D ρ`) with `P` and `m` continuous, `β ≥ 0`, `S(0) > 0`,
`I(0) > 0` and `ρ(0) ≤ 1`, let `S(t) → S_f` as `t → ∞`, and let `k > 0` with `P(m(I(t))) ≥ k` for
every `t ≥ 0`. Then `1 - ρ` is integrable on `(0, ∞)` and
`β I(0) ∫₀^∞ (1 - ρ(t)) dt ≤ log (S(0) / S_f)`.

Source: S. Ghosh, M. Banerjee and V. Volpert, *An age-distributed immuno-epidemiological model with
information-based vaccination decision*, arXiv:2404.00365v1 (2024), Section 4.1, (4.7), and Section
3.2, Lemma 1 and its proof (the cohort bound under (2.10)). -/
theorem mul_integral_le_log_div (h : IsSolution β r d P m S I R D ρ) (hP : Continuous P)
    (hm : Continuous m) (hβ : 0 ≤ β) (hS₀ : 0 < S 0) (hI₀ : 0 < I 0) (hρ₀ : ρ 0 ≤ 1) {k : ℝ}
    (hk0 : 0 < k) (hk : ∀ t, 0 ≤ t → k ≤ P (m (I t))) {Sf : ℝ} (hSf : Tendsto S atTop (𝓝 Sf)) :
    IntegrableOn (fun t => 1 - ρ t) (Ioi 0) ∧
      β * I 0 * ∫ t in Ioi 0, (1 - ρ t) ≤ Real.log (S 0 / Sf) := by
  obtain ⟨hint, -⟩ := h.integral_le_of_le_propensity hP hm hβ hS₀.le hI₀ hρ₀ hk0 hk hSf
  have hu0 : ∀ t, 0 ≤ t → 0 ≤ 1 - ρ t := fun t ht => h.one_sub_vaccinated_nonneg hP hm hρ₀ ht
  have hle : ∀ t ∈ Ioi (0 : ℝ), I 0 * (1 - ρ t) ≤ (1 - ρ t) * I t := fun t ht => by
    nlinarith [hu0 t (le_of_lt ht), h.initial_le_infected hP hm hβ hS₀.le hI₀ hρ₀ (le_of_lt ht)]
  have hint' : IntegrableOn (fun t => 1 - ρ t) (Ioi 0) := by
    have hmeas : AEStronglyMeasurable (fun t => 1 - ρ t) (volume.restrict (Ioi 0)) :=
      ((continuousOn_const.sub h.continuousOn_vaccinated).mono
        Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
    refine Integrable.mono' (hint.div_const (I 0)) hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (hu0 t (le_of_lt ht)), le_div_iff₀ hI₀]
    linarith [hle t ht]
  refine ⟨hint', ?_⟩
  have hmono : I 0 * ∫ t in Ioi 0, (1 - ρ t) ≤ ∫ t in Ioi 0, (1 - ρ t) * I t := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hint'.const_mul (I 0)) hint measurableSet_Ioi hle
  rw [h.log_div_eq_of_integrable hS₀ hI₀ hSf hint, mul_assoc]
  exact mul_le_mul_of_nonneg_left hmono hβ

/-- **Some susceptibles are always infected.** Let `(S, I, R, D, ρ)` solve the model
(`IsSolution β r d P m S I R D ρ`) with `P` and `m` continuous, `β > 0`, `S(0) > 0`, `I(0) > 0`
and `ρ(0) < 1`, let `S(t) → S_f` as `t → ∞`, and let `k > 0` with `P(m(I(t))) ≥ k` for every
`t ≥ 0`. Then `β I(0) ∫₀^∞ (1 - ρ(t)) dt > 0` and `S_f < S(0)`.

Source: S. Ghosh, M. Banerjee and V. Volpert, *An age-distributed immuno-epidemiological model with
information-based vaccination decision*, arXiv:2404.00365v1 (2024), Section 4.1, (4.7), and Section
3.2, Lemma 1 and its proof (the cohort bound under (2.10)). -/
theorem lt_initial (h : IsSolution β r d P m S I R D ρ) (hP : Continuous P) (hm : Continuous m)
    (hβ : 0 < β) (hS₀ : 0 < S 0) (hI₀ : 0 < I 0) (hρ₀ : ρ 0 < 1) {k : ℝ} (hk0 : 0 < k)
    (hk : ∀ t, 0 ≤ t → k ≤ P (m (I t))) {Sf : ℝ} (hSf : Tendsto S atTop (𝓝 Sf)) :
    0 < β * I 0 * ∫ t in Ioi 0, (1 - ρ t) ∧ Sf < S 0 := by
  obtain ⟨hint, hle⟩ := h.mul_integral_le_log_div hP hm hβ.le hS₀ hI₀ hρ₀.le hk0 hk hSf
  have hpos1 : 0 < ∫ t in (0 : ℝ)..1, (1 - ρ t) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (((continuousOn_const.sub h.continuousOn_vaccinated).mono
        Icc_subset_Ici_self).intervalIntegrable_of_Icc zero_le_one)
      (fun x hx => by
        rw [h.one_sub_vaccinated_eq hP hm hx.1.le]
        exact mul_pos (sub_pos.2 hρ₀) (Real.exp_pos _)) one_pos
  have hpos : 0 < ∫ t in Ioi 0, (1 - ρ t) := by
    refine hpos1.trans_le ?_
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_mono_set hint ((ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
      h.one_sub_vaccinated_nonneg hP hm hρ₀.le (le_of_lt ht))
      (Eventually.of_forall Ioc_subset_Ioi_self)
  have hlogpos : 0 < Real.log (S 0 / Sf) := lt_of_lt_of_le (mul_pos (mul_pos hβ hI₀) hpos) hle
  refine ⟨mul_pos (mul_pos hβ hI₀) hpos, lt_of_not_ge fun hge => ?_⟩
  have hSf0 : 0 < Sf := hS₀.trans_le hge
  have := Real.log_nonpos (div_nonneg hS₀.le hSf0.le) ((div_le_one hSf0).2 hge)
  linarith

end IsSolution

/-- **A higher minimal vaccination propensity raises the bound `x*`.** Let `β > 0`, `ρ₀ < 1`,
`S₀ > 0`, `I₀ > 0` and `0 < k₁ < k₂` be real numbers. Then
`Real.logAffineRoot (β (1 - ρ₀) S₀ / k₁) (1 + I₀ / S₀)` is smaller than
`Real.logAffineRoot (β (1 - ρ₀) S₀ / k₂) (1 + I₀ / S₀)`: a higher `k` lowers
`Λ = β (1 - ρ₀) S₀ / k` and so raises the lower bound `x*` on the surviving fraction.

Source: S. Ghosh, M. Banerjee and V. Volpert, *An age-distributed immuno-epidemiological model with
information-based vaccination decision*, arXiv:2404.00365v1 (2024), Section 4.1, the dependence of
`x*` on the minimal probability of vaccination `k` after (4.13). -/
theorem logAffineRoot_lt_of_lt {β ρ₀ S₀ I₀ k₁ k₂ : ℝ} (hβ : 0 < β) (hρ₀ : ρ₀ < 1)
    (hS₀ : 0 < S₀) (hI₀ : 0 < I₀) (hk₁ : 0 < k₁) (hk : k₁ < k₂) :
    Real.logAffineRoot (β * (1 - ρ₀) * S₀ / k₁) (1 + I₀ / S₀) <
      Real.logAffineRoot (β * (1 - ρ₀) * S₀ / k₂) (1 + I₀ / S₀) := by
  have ha : 0 < β * (1 - ρ₀) * S₀ := mul_pos (mul_pos hβ (sub_pos.2 hρ₀)) hS₀
  have hc : 1 < 1 + I₀ / S₀ := by
    have := div_pos hI₀ hS₀
    linarith
  exact Real.strictAntiOn_logAffineRoot hc (mem_Ioi.2 (div_pos ha (hk₁.trans hk)))
    (mem_Ioi.2 (div_pos ha hk₁)) (div_lt_div_of_pos_left ha hk₁ hk)

end Domains.Biology.Epidemiology.InformationVaccinationFinalSize
