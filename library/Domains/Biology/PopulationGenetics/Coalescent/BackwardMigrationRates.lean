/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.AncestralHazards
public import MathlibExt.Probability.Process.PoissonPointProcess
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Probability.ProductMeasure
import MathlibExt.Probability.Reliability.HazardRate
import MathlibExt.Analysis.SpecialFunctions.Integrals.AffineReciprocal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Backward migration rates under time-varying population sizes

The model of Heled, Bryant and Drummond (2013), with prescribed time-dependent effective sizes
`ν k t` and emigration fractions `m k j t`, time running backwards from the present. For positive
sizes, nonnegative migration rates and event rates that are locally integrable on nonnegative times,
a lineage configuration `l` and a starting time `τ ≥ 0` give one non-homogeneous Poisson clock for
each competing event, a coalescence in one population or a backward move between two, with the rates
`eventRate ν m l` of `Domains.Biology.PopulationGenetics.Coalescent.AncestralHazards`.

`backwardMigrationRates` constructs the family of clock laws and proves the properties that its
type asks for. Each clock is the sum of independent Poisson point processes with the finite
intensities `h(t) dt` on the unit windows `(τ + n, τ + n + 1]`, `n : ℕ`: the image under
`Measure.sum` of the product `Measure.infinitePi` of their laws. The channels are independent.
The restriction of a clock to a window `[τ, T]` is the finite-window Poisson law, because the
restriction theorem `MathlibExt.Probability.PoissonPointProcess.map_restrict_pi` splits that law
into its pieces on the unit windows. The elapsed wait from `τ` to the first point of a clock (`∞` if
it has none) is computed from these window laws; it has the law of the inverse transform
`ProbabilityTheory.IntegratedHazardClock.wait` of a uniform variable, which agrees with
`inverseWaiting` on `(0, 1)`. The construction and the proofs are derived here; the source states
the model.

## References

* J. Heled, D. Bryant and A. J. Drummond, *Simulating gene trees under the multispecies
  coalescent and time-dependent migration*, BMC Evolutionary Biology 13 (2013), 44,
  Implementation, Equations 1–5, “Migration under a species tree” and “Simulating a gene
  tree with migration under the multispecies coalescent”. <https://doi.org/10.1186/1471-2148-13-44>
-/

@[expose] public section

namespace WantedExt.Biology.BackwardMigrationRatesWanted

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval
open Domains.Biology.PopulationGenetics.Coalescent.AncestralHazards (Channel backwardRate eventRate)

/-- Forward migrants per unit time; `m` is an emigration fraction. -/
def forwardFlow {K : Type*} (ν : K → ℝ → ℝ) (m : K → K → ℝ → ℝ)
    (k j : K) (t : ℝ) : ℝ := m k j t * ν k t

/-- For a locally integrable rate `h ≥ 0`, start `τ` and `w ≥ 0`, the waiting-time density
`h (τ + w) * exp (-∫ s in τ..τ + w, h s)`. -/
noncomputable def waitingDensity (h : ℝ → ℝ) (τ w : ℝ) : ℝ :=
  h (τ + w) * Real.exp (-(∫ s in τ..τ + w, h s))

/-- For `u ∈ (0, 1)`, the least `w ≥ 0` with `-log (1 - u) ≤ ∫ s in τ..τ + w, h s`, and `∞` if
there is none; `∞` for `u ∈ {0, 1}`. -/
noncomputable def inverseWaiting (h : ℝ → ℝ) (τ : ℝ) (u : unitInterval) : ℝ≥0∞ :=
  if 0 < (u : ℝ) ∧ (u : ℝ) < 1 then
    sInf {v | ∃ w : ℝ, 0 ≤ w ∧ v = ENNReal.ofReal w ∧
      -Real.log (1 - (u : ℝ)) ≤ ∫ s in τ..τ + w, h s}
  else ∞

/-- The infimum of `t - τ` over `t ≥ τ` with `η [τ, t] ≠ 0`, or `∞` if this set
is empty. -/
noncomputable def firstWaiting (τ : ℝ) (η : Measure ℝ) : ℝ≥0∞ :=
  sInf {v | ∃ t : ℝ, τ ≤ t ∧ v = ENNReal.ofReal (t - τ) ∧ η (Icc τ t) ≠ 0}

/-- For a probability measure `μ`, the subprobability law of finite waits on the real line. -/
noncomputable def finiteWaitingLaw (μ : Measure ℝ≥0∞) : Measure ℝ :=
  (μ.restrict {w | w ≠ ∞}).map ENNReal.toReal

/-- The finite-window Poisson law with intensity `max(h(t), 0) dt`. -/
noncomputable def windowLaw (h : ℝ → ℝ) (τ T : ℝ)
    (hi : IntegrableOn h (Icc τ T)) : Measure (Measure ℝ) := by
  letI := isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  exact MathlibExt.Probability.PoissonPointProcess.poissonPointProcess
    ((volume.restrict (Icc τ T)).withDensity (fun t => ENNReal.ofReal (h t)))

/-- Independent continuous uniforms, one for each competing event. -/
noncomputable def noiseLaw (K : Type*) [Fintype K] [DecidableEq K] :
    Measure (Channel K → unitInterval) := Measure.pi fun _ => volume

/-- The infimum of all waiting times, infinite if every clock is infinite. -/
noncomputable def nextWaiting {K : Type*} (w : Channel K → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ e, w e

/-- Choose a finite earliest event, breaking ties arbitrarily; `none` means no finite minimizer. -/
noncomputable def nextEvent {K : Type*} (w : Channel K → ℝ≥0∞) : Option (Channel K) := by
  classical
  exact if he : ∃ e, w e = nextWaiting w ∧ w e < ∞ then some he.choose else none

/-- `(a₁ + b₁ t)(a₂ + b₂ t) / (a₃ + b₃ t)`, the backward rate when the emigration fraction, the
source size and the receiving size are affine (Eq. (5)). -/
noncomputable def linearMigrationRate (a₁ b₁ a₂ b₂ a₃ b₃ t : ℝ) : ℝ :=
  (a₁ + b₁ * t) * (a₂ + b₂ * t) / (a₃ + b₃ * t)

/-- `(b₁ b₂ / a₃) X² + ((a₁ b₂ + b₁ a₂) / a₃) X + a₁ a₂ / a₃`, the expansion of
`(a₁ + b₁ X)(a₂ + b₂ X) / a₃`. -/
noncomputable def constantSizePolynomial (a₁ b₁ a₂ b₂ a₃ : ℝ) : Polynomial ℝ :=
  Polynomial.C (b₁ * b₂ / a₃) * Polynomial.X ^ 2 +
    Polynomial.C ((a₁ * b₂ + b₁ * a₂) / a₃) * Polynomial.X +
    Polynomial.C (a₁ * a₂ / a₃)

/-- Allocate the forward flow into the union in proportion to a daughter's size. -/
noncomputable def daughterFlow (νA mAB νD νB : ℝ) : ℝ := mAB * νA * (νD / νB)

end WantedExt.Biology.BackwardMigrationRatesWanted

end

public section

namespace WantedExt.Biology.BackwardMigrationRatesWanted

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval
open Domains.Biology.PopulationGenetics.Coalescent.AncestralHazards (Channel backwardRate eventRate)

/-! ### Elementary clauses -/

open Domains.Biology.PopulationGenetics.Coalescent.AncestralHazards (eventRate_nonneg)
open ProbabilityTheory.IntegratedHazardClock (survival eventDensity wait measurable_wait
  volume_wait_gt integral_at_wait epochIntensity poisson_zero_eq_wait_tail)

local notation "PPP" => MathlibExt.Probability.PoissonPointProcess.poissonPointProcess

-- Affine inputs on an interval give the rational rate.
private theorem backwardRate_eq_linearMigrationRate {K : Type*} (ν : K → ℝ → ℝ)
    (m : K → K → ℝ → ℝ) (k j : K) (a₁ b₁ a₂ b₂ a₃ b₃ L R : ℝ)
    (h : ∀ t ∈ Icc L R, m j k t = a₁ + b₁ * t ∧ ν j t = a₂ + b₂ * t ∧ ν k t = a₃ + b₃ * t) :
    ∀ t ∈ Icc L R, backwardRate ν m k j t = linearMigrationRate a₁ b₁ a₂ b₂ a₃ b₃ t := by
  intro t ht
  obtain ⟨h₁, h₂, h₃⟩ := h t ht
  rw [backwardRate, linearMigrationRate, h₁, h₂, h₃]

-- The decompositions of the rational rate and their integrals.
private theorem linearMigrationRate_closedForm (a₁ b₁ a₂ b₂ a₃ b₃ L R : ℝ) (hLR : L < R)
    (hpos : ∀ t ∈ Icc L R, 0 < a₃ + b₃ * t) :
    let f := linearMigrationRate a₁ b₁ a₂ b₂ a₃ b₃
    (b₃ ≠ 0 → ∃ c₀ c₁ c₂ : ℝ,
      (∀ t ∈ Icc L R, f t = c₀ + c₁ * t + c₂ / (a₃ + b₃ * t)) ∧
      (∀ s ∈ Icc L R, ∀ t ∈ Icc L R,
        (∫ x in s..t, f x) = c₀ * (t - s) + c₁ / 2 * (t ^ 2 - s ^ 2) +
          c₂ / b₃ * Real.log ((a₃ + b₃ * t) / (a₃ + b₃ * s)))) ∧
    (b₃ = 0 →
      let q := constantSizePolynomial a₁ b₁ a₂ b₂ a₃
      (∀ t ∈ Icc L R, f t = q.eval t) ∧ q.natDegree ≤ 2 ∧
      (b₁ * b₂ ≠ 0 → q.natDegree = 2) ∧
      (∀ s ∈ Icc L R, ∀ t ∈ Icc L R,
        (∫ x in s..t, f x) = a₁ * a₂ / a₃ * (t - s) +
          (a₁ * b₂ + b₁ * a₂) / (2 * a₃) * (t ^ 2 - s ^ 2) +
          b₁ * b₂ / (3 * a₃) * (t ^ 3 - s ^ 3))) := by
  intro f
  constructor
  · intro hb
    obtain ⟨c₁, hc₁⟩ : ∃ c : ℝ, c = b₁ * b₂ / b₃ := ⟨_, rfl⟩
    obtain ⟨c₀, hc₀⟩ : ∃ c : ℝ, c = (a₁ * b₂ + b₁ * a₂ - a₃ * c₁) / b₃ := ⟨_, rfl⟩
    obtain ⟨c₂, hc₂⟩ : ∃ c : ℝ, c = a₁ * a₂ - a₃ * c₀ := ⟨_, rfl⟩
    have hf : ∀ t ∈ Icc L R, f t = c₀ + c₁ * t + c₂ / (a₃ + b₃ * t) := by
      intro t ht
      have hne : a₃ + b₃ * t ≠ 0 := (hpos t ht).ne'
      have hnum : (a₁ + b₁ * t) * (a₂ + b₂ * t) = (c₀ + c₁ * t) * (a₃ + b₃ * t) + c₂ := by
        rw [hc₂, hc₀, hc₁]
        field_simp
        ring
      simp only [f, linearMigrationRate]
      rw [hnum, add_div, mul_div_cancel_right₀ _ hne]
    refine ⟨c₀, c₁, c₂, hf, fun s hs t ht => ?_⟩
    have hsub : uIcc s t ⊆ Icc L R := uIcc_subset_Icc hs ht
    have key := integral_affine_reciprocal c₀ c₁ c₂ a₃ b₃ s t hb (fun x hx => hpos x (hsub hx))
    simp only at key
    rw [intervalIntegral.integral_congr (fun x hx => hf x (hsub hx)), key,
      Real.log_div (hpos t ht).ne' (hpos s hs).ne']
    ring
  · intro hb q
    have ha : 0 < a₃ := by simpa [hb] using hpos L ⟨le_rfl, hLR.le⟩
    have hq : ∀ t, q.eval t =
        a₁ * a₂ / a₃ + (a₁ * b₂ + b₁ * a₂) / a₃ * t + b₁ * b₂ / a₃ * t ^ 2 := by
      intro t
      simp only [q, constantSizePolynomial, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      ring
    have hf : ∀ t ∈ Icc L R, f t = q.eval t := by
      intro t _
      rw [hq]
      simp only [f, linearMigrationRate, hb, zero_mul, add_zero]
      field_simp
      ring
    refine ⟨hf, Polynomial.natDegree_quadratic_le,
      fun h => Polynomial.natDegree_quadratic (div_ne_zero h ha.ne'), fun s hs t ht => ?_⟩
    have hsub : uIcc s t ⊆ Icc L R := uIcc_subset_Icc hs ht
    have key := integral_quadratic (a₁ * a₂ / a₃) ((a₁ * b₂ + b₁ * a₂) / a₃) (b₁ * b₂ / a₃) s t
    simp only at key
    rw [intervalIntegral.integral_congr (fun x hx => (hf x (hsub hx)).trans (hq x)), key]
    field_simp
    ring

-- Proportional allocation into two daughter populations.
private theorem daughterFlow_split (νA νB₁ νB₂ mAB mBA : ℝ) (hA : 0 < νA) (h₁ : 0 < νB₁)
    (h₂ : 0 < νB₂) :
    daughterFlow νA mAB νB₁ (νB₁ + νB₂) + daughterFlow νA mAB νB₂ (νB₁ + νB₂) = mAB * νA ∧
      daughterFlow νA mAB νB₁ (νB₁ + νB₂) / νB₁ = mAB * νA / (νB₁ + νB₂) ∧
      daughterFlow νA mAB νB₂ (νB₁ + νB₂) / νB₂ = mAB * νA / (νB₁ + νB₂) ∧
      mBA * νB₁ / νA + mBA * νB₂ / νA = mBA * (νB₁ + νB₂) / νA := by
  have hB : νB₁ + νB₂ ≠ 0 := (add_pos h₁ h₂).ne'
  have hA' := hA.ne'
  have h₁' := h₁.ne'
  have h₂' := h₂.ne'
  simp only [daughterFlow]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp

-- The uniform noise coordinates are independent.
private theorem iIndepFun_noiseLaw (K : Type*) [Fintype K] [DecidableEq K] :
    iIndepFun (fun e (u : Channel K → unitInterval) => (u e : ℝ)) (noiseLaw K) :=
  iIndepFun_pi (X := fun _ (x : unitInterval) => (x : ℝ))
    fun _ => measurable_subtype_coe.aemeasurable

-- Each noise coordinate is uniform on `(0, 1)`.
private theorem hasLaw_noiseLaw (K : Type*) [Fintype K] [DecidableEq K] (e : Channel K) :
    HasLaw (fun u : Channel K → unitInterval => (u e : ℝ)) (volume.restrict (Ioo (0 : ℝ) 1))
      (noiseLaw K) := by
  have h := unitInterval.measurePreserving_coe.comp_hasLaw
    (measurePreserving_eval (fun _ : Channel K => (volume : Measure unitInterval)) e).hasLaw
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact h

-- The chosen next event is a finite earliest one, and there is none only if all clocks are `∞`.
private theorem nextEvent_spec {K : Type*} [Finite K] (w : Channel K → ℝ≥0∞) :
    match nextEvent w with
    | none => ∀ e, w e = ∞
    | some e => w e = nextWaiting w ∧ w e < ∞ ∧ ∀ j, w e ≤ w j := by
  have hmin : ∀ e, w e < ∞ → ∃ e', w e' = nextWaiting w ∧ w e' < ∞ := by
    intro e he
    have : Nonempty (Channel K) := ⟨e⟩
    obtain ⟨e', he'⟩ := Finite.exists_min w
    have heq : w e' = nextWaiting w := le_antisymm (le_iInf he') (iInf_le _ _)
    exact ⟨e', heq, (he' e).trans_lt he⟩
  rcases hx : nextEvent w with _ | e
  · change ∀ e, w e = ∞
    intro e
    by_contra hne
    obtain ⟨e', he'⟩ := hmin e (lt_top_iff_ne_top.2 hne)
    unfold nextEvent at hx
    rw [dite_eq_left (show ∃ e, w e = nextWaiting w ∧ w e < ∞ from ⟨e', he'⟩)] at hx
    exact Option.some_ne_none _ hx
  · change w e = nextWaiting w ∧ w e < ∞ ∧ ∀ j, w e ≤ w j
    unfold nextEvent at hx
    by_cases hex : ∃ e, w e = nextWaiting w ∧ w e < ∞
    · rw [dite_eq_left hex] at hx
      obtain rfl := Option.some.inj hx
      obtain ⟨h₁, h₂⟩ := hex.choose_spec
      exact ⟨h₁, h₂, fun j => by rw [h₁]; exact iInf_le _ j⟩
    · rw [dite_eq_right hex] at hx
      exact absurd hx (Option.some_ne_none e).symm

/-! ### Inverse transform -/

-- On `(0, 1)` the inverse transform is the earliest-crossing wait.
private theorem inverseWaiting_eq_wait (h : ℝ → ℝ) (τ : ℝ) {u : unitInterval}
    (hu0 : 0 < (u : ℝ)) (hu1 : (u : ℝ) < 1) : inverseWaiting h τ u = wait h τ u := by
  classical
  have h1u : 0 < 1 - (u : ℝ) := by linarith
  have hlog : ∀ t, ((u : ℝ) ≤ 1 - survival h τ t ↔
      -Real.log (1 - (u : ℝ)) ≤ ∫ s in τ..t, h s) := by
    intro t
    have e1 : ((u : ℝ) ≤ 1 - survival h τ t) ↔ survival h τ t ≤ 1 - (u : ℝ) := by
      constructor <;> intro hh <;> linarith
    rw [e1, survival, ← Real.le_log_iff_exp_le h1u, neg_le]
  let T := {t | τ ≤ t ∧ (u : ℝ) ≤ 1 - survival h τ t}
  let F : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (t - τ)
  have hS : {v | ∃ w : ℝ, 0 ≤ w ∧ v = ENNReal.ofReal w ∧
      -Real.log (1 - (u : ℝ)) ≤ ∫ s in τ..τ + w, h s} = F '' T := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl, hc⟩
      refine ⟨τ + w, ⟨by linarith, (hlog _).2 hc⟩, ?_⟩
      simp only [F, add_sub_cancel_left]
    · rintro ⟨t, ⟨ht, hc⟩, rfl⟩
      refine ⟨t - τ, sub_nonneg.2 ht, rfl, ?_⟩
      rw [add_sub_cancel]
      exact (hlog t).1 hc
  have hiw : inverseWaiting h τ u = sInf (F '' T) := by
    unfold inverseWaiting
    split_ifs with hc
    · rw [hS]
    · exact absurd ⟨hu0, hu1⟩ hc
  rw [hiw]
  change sInf (F '' T) = (if T.Nonempty then ENNReal.ofReal (sInf T - τ) else ⊤)
  split_ifs with hne
  · have hF : Monotone F := fun a b hab => ENNReal.ofReal_le_ofReal (sub_le_sub_right hab τ)
    have hc : ContinuousAt F (sInf T) :=
      (ENNReal.continuous_ofReal.comp (continuous_sub_right τ)).continuousAt
    exact (hF.map_csInf_of_continuousAt hc hne ⟨τ, fun _ ht => ht.1⟩).symm
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, image_empty, sInf_empty]

-- The inverse transform agrees with the wait except at the endpoints.
private theorem inverseWaiting_ae_eq_wait (h : ℝ → ℝ) (τ : ℝ) :
    inverseWaiting h τ =ᵐ[volume] wait h τ := by
  have hfull : ∀ᵐ u : unitInterval ∂volume, 0 < (u : ℝ) ∧ (u : ℝ) < 1 := by
    rw [ae_iff]
    refine measure_mono_null (t := ({0, 1} : Set unitInterval)) ?_
      ((Set.toFinite _).measure_zero _)
    intro u hu
    simp only [Set.mem_ofPred_eq, not_and_or, not_lt] at hu
    rcases hu with hu | hu
    · exact Or.inl (Subtype.ext (le_antisymm hu u.2.1))
    · exact Or.inr (Subtype.ext (le_antisymm u.2.2 hu))
  filter_upwards [hfull] with u hu
  exact inverseWaiting_eq_wait h τ hu.1 hu.2

private theorem aemeasurable_inverseWaiting (h : ℝ → ℝ) (τ : ℝ) :
    AEMeasurable (inverseWaiting h τ) volume :=
  (measurable_wait h τ).aemeasurable.congr (inverseWaiting_ae_eq_wait h τ).symm

/-! ### Finite Poisson point processes -/

private theorem sum_measure_apply {E ι : Type*} [MeasurableSpace E] (s : Finset ι)
    (μ : ι → Measure E) (t : Set E) : (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem measurable_restrict' {E : Type*} [MeasurableSpace E] {S : Set E}
    (hS : MeasurableSet S) : Measurable fun η : Measure E => η.restrict S :=
  Measure.measurable_measure.2 fun s hs => by
    simpa only [Measure.restrict_apply hs] using Measure.measurable_coe (hs.inter hS)

private theorem measurable_sum_fintype {E ι : Type*} [MeasurableSpace E] [Fintype ι] :
    Measurable fun x : ι → Measure E => ∑ i, x i := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp_rw [sum_measure_apply]
  exact Finset.measurable_sum _ fun i _ => (Measure.measurable_coe hs).comp (measurable_pi_apply i)

private theorem measurable_sum_nat {E : Type*} [MeasurableSpace E] :
    Measurable fun ξ : ℕ → Measure E => Measure.sum ξ := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp_rw [Measure.sum_apply _ hs]
  exact Measurable.tsum fun n => (Measure.measurable_coe hs).comp (measurable_pi_apply n)

private theorem ppp_congr {E : Type*} [MeasurableSpace E] {μ ν : Measure E} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : μ = ν) : PPP μ = PPP ν := by
  subst h
  rfl

-- A set of zero intensity carries no point almost surely.
private theorem ppp_ae_eq_zero {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsFiniteMeasure μ] {S : Set E} (hS : MeasurableSet S) (h0 : μ S = 0) :
    ∀ᵐ η ∂PPP μ, η S = 0 := by
  have hmap := MathlibExt.Probability.PoissonPointProcess.map_apply_eq_poissonMeasure μ hS
  rw [h0, ENNReal.toNNReal_zero] at hmap
  have hm : Measurable fun η : Measure E => η S := Measure.measurable_coe hS
  rw [ae_iff]
  have hset : {η : Measure E | ¬η S = 0} = (fun η => η S) ⁻¹' {(0 : ℝ≥0∞)}ᶜ := rfl
  rw [hset, ← Measure.map_apply hm (measurableSet_singleton _).compl, hmap,
    Measure.map_apply measurable_from_nat (measurableSet_singleton _).compl]
  have hpre : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {(0 : ℝ≥0∞)}ᶜ = ({0} : Set ℕ)ᶜ := by
    ext n
    simp
  rw [hpre, prob_compl_eq_one_sub (measurableSet_singleton 0), poissonMeasure_singleton]
  simp

-- The restriction to one measurable set (the restriction theorem for a single set).
private theorem ppp_map_restrict {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsFiniteMeasure μ] {S : Set E} (hS : MeasurableSet S) :
    (PPP μ).map (fun η => η.restrict S) = PPP (μ.restrict S) := by
  have h := MathlibExt.Probability.PoissonPointProcess.map_restrict_pi μ (fun _ : Unit => S)
    (fun _ => hS) (Subsingleton.pairwise)
  have h2 := congrArg (Measure.map (fun x : Unit → Measure E => x ())) h
  rw [Measure.map_map (measurable_pi_apply ()) (Measurable.of_eval fun _ =>
    measurable_restrict' hS), (measurePreserving_eval (fun _ : Unit => PPP (μ.restrict S))
    ()).map_eq] at h2
  exact h2

-- A finite Poisson law is the superposition of its restrictions to a partition of its support.
private theorem ppp_eq_map_sum {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsFiniteMeasure μ] {ι : Type*} [Fintype ι] (A : ι → Set E) (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) (hc : μ (⋃ i, A i)ᶜ = 0) :
    PPP μ = (Measure.pi fun i => PPP (μ.restrict (A i))).map (fun x => ∑ i, x i) := by
  rw [← MathlibExt.Probability.PoissonPointProcess.map_restrict_pi μ A hA hd,
    Measure.map_map measurable_sum_fintype
      (Measurable.of_eval fun i => measurable_restrict' (hA i))]
  have hU : MeasurableSet (⋃ i, A i) := MeasurableSet.iUnion hA
  conv_lhs => rw [← Measure.map_id (μ := PPP μ)]
  refine Measure.map_congr ?_
  filter_upwards [ppp_ae_eq_zero μ hU.compl hc] with η hη
  ext s hs
  simp only [Function.comp_apply, id, sum_measure_apply, Measure.restrict_apply hs]
  have hdisj : Pairwise (Function.onFun Disjoint fun i => s ∩ A i) := fun i j hij =>
    (hd hij).mono inter_subset_right inter_subset_right
  have hsum : ∑ i, η (s ∩ A i) = η (s ∩ ⋃ i, A i) := by
    rw [inter_iUnion, measure_iUnion hdisj (fun i => hs.inter (hA i)), tsum_fintype]
  have hnull : η (s \ ⋃ i, A i) = 0 := measure_mono_null (fun x hx => hx.2) hη
  rw [hsum, ← measure_inter_add_sdiff s hU, hnull, add_zero]

/-! ### The clocks -/

/-- The intensity `max(h(t), 0) dt` on the window `(τ + n, τ + n + 1]`. -/
private noncomputable def pieceIntensity (h : ℝ → ℝ) (τ : ℝ) (n : ℕ) : Measure ℝ :=
  (volume.restrict (Ioc (τ + n) (τ + n + 1))).withDensity (fun t => ENNReal.ofReal (h t))

/-- The Poisson law on the window `(τ + n, τ + n + 1]` when its intensity is finite. -/
private noncomputable def pieceLaw (h : ℝ → ℝ) (τ : ℝ) (n : ℕ) : Measure (Measure ℝ) := by
  classical
  exact if hf : IsFiniteMeasure (pieceIntensity h τ n) then
    @MathlibExt.Probability.PoissonPointProcess.poissonPointProcess ℝ _
      (pieceIntensity h τ n) hf
  else Measure.dirac 0

private theorem isProbabilityMeasure_pieceLaw (h : ℝ → ℝ) (τ : ℝ) (n : ℕ) :
    IsProbabilityMeasure (pieceLaw h τ n) := by
  classical
  unfold pieceLaw
  split_ifs with hf
  · infer_instance
  · infer_instance

attribute [local instance] isProbabilityMeasure_pieceLaw

private theorem pieceLaw_eq (h : ℝ → ℝ) (τ : ℝ) (n : ℕ)
    [hf : IsFiniteMeasure (pieceIntensity h τ n)] :
    pieceLaw h τ n = PPP (pieceIntensity h τ n) := by
  classical
  unfold pieceLaw
  rw [dite_eq_left hf]

/-- If every unit window `(τ + n, τ + n + 1]` has finite intensity, the clock is the sum of
independent Poisson point processes on these windows. A window of infinite intensity instead
contributes the zero measure almost surely. -/
private noncomputable def clockLaw (h : ℝ → ℝ) (τ : ℝ) : Measure (Measure ℝ) :=
  (Measure.infinitePi (pieceLaw h τ)).map fun ξ => Measure.sum ξ

private theorem isProbabilityMeasure_clockLaw (h : ℝ → ℝ) (τ : ℝ) :
    IsProbabilityMeasure (clockLaw h τ) := by
  unfold clockLaw
  infer_instance

attribute [local instance] isProbabilityMeasure_clockLaw

private theorem isFiniteMeasure_pieceIntensity {h : ℝ → ℝ} {τ : ℝ}
    (hi : ∀ T', τ ≤ T' → IntegrableOn h (Icc τ T')) (n : ℕ) :
    IsFiniteMeasure (pieceIntensity h τ n) := by
  have hsub : Ioc (τ + n) (τ + n + 1) ⊆ Icc τ (τ + n + 1) := fun x hx =>
    ⟨by linarith [hx.1, (n.cast_nonneg : (0 : ℝ) ≤ n)], hx.2⟩
  exact isFiniteMeasure_withDensity_ofReal
    ((hi (τ + n + 1) (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])).mono_set hsub).2

-- Every unit window lies at or after `τ`.
private theorem clockLaw_ae_Iio (h : ℝ → ℝ) (τ : ℝ)
    (hi : ∀ T', τ ≤ T' → IntegrableOn h (Icc τ T')) :
    ∀ᵐ η ∂clockLaw h τ, η (Iio τ) = 0 := by
  have hmeas : MeasurableSet {η : Measure ℝ | η (Iio τ) = 0} :=
    (Measure.measurable_coe measurableSet_Iio) (measurableSet_singleton 0)
  rw [clockLaw, ae_map_iff measurable_sum_nat.aemeasurable hmeas]
  have hn : ∀ n : ℕ, ∀ᵐ ξ ∂Measure.infinitePi (pieceLaw h τ), ξ n (Iio τ) = 0 := by
    intro n
    have := isFiniteMeasure_pieceIntensity hi n
    have hz : pieceIntensity h τ n (Iio τ) = 0 := by
      refine withDensity_absolutelyContinuous _ _ ?_
      rw [Measure.restrict_apply measurableSet_Iio]
      convert measure_empty (μ := (volume : Measure ℝ))
      ext x
      simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_empty_iff_false, iff_false, not_and]
      intro hx h1
      linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    have h1 := ppp_ae_eq_zero (pieceIntensity h τ n) measurableSet_Iio hz
    rw [← pieceLaw_eq, ← Measure.infinitePi_map_eval (pieceLaw h τ) n] at h1
    exact (ae_map_iff (measurable_pi_apply n).aemeasurable hmeas).1 h1
  filter_upwards [ae_all_iff.2 hn] with ξ hξ
  rw [Measure.sum_apply _ measurableSet_Iio, tsum_eq_zero_iff]
  exact hξ

-- The restriction of a clock to a window `[τ, T]` is the finite-window Poisson law.
private theorem clockLaw_map_restrict (h : ℝ → ℝ) (τ T : ℝ) (hT : τ ≤ T)
    (hi : ∀ T', τ ≤ T' → IntegrableOn h (Icc τ T')) :
    (clockLaw h τ).map (fun η => η.restrict (Icc τ T)) = windowLaw h τ T (hi T hT) := by
  classical
  have hfin : ∀ n, IsFiniteMeasure (pieceIntensity h τ n) := isFiniteMeasure_pieceIntensity hi
  have hS : MeasurableSet (Icc τ T) := measurableSet_Icc
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈T - τ⌉₊ := ⟨_, rfl⟩
  have hTN : T ≤ τ + N := by rw [hN]; linarith [Nat.le_ceil (T - τ)]
  -- the pieces from `N` on miss the window
  have hmiss : ∀ n, N ≤ n → pieceIntensity h τ n (Icc τ T) = 0 := by
    intro n hn
    refine withDensity_absolutelyContinuous _ _ ?_
    rw [Measure.restrict_apply hS]
    convert measure_empty (μ := (volume : Measure ℝ))
    ext x
    simp only [mem_inter_iff, mem_Icc, mem_Ioc, mem_empty_iff_false, iff_false, not_and]
    intro hxS hxT hx
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith [hxS.2]
  have hmeasS : MeasurableSet {η : Measure ℝ | η (Icc τ T) = 0} :=
    (Measure.measurable_coe hS) (measurableSet_singleton 0)
  have hae : ∀ᵐ ξ ∂Measure.infinitePi (pieceLaw h τ), ∀ n, N ≤ n → ξ n (Icc τ T) = 0 := by
    rw [ae_all_iff]
    intro n
    by_cases hn : N ≤ n
    · have h1 := ppp_ae_eq_zero (pieceIntensity h τ n) hS (hmiss n hn)
      rw [← pieceLaw_eq, ← Measure.infinitePi_map_eval (pieceLaw h τ) n] at h1
      filter_upwards [(ae_map_iff (measurable_pi_apply n).aemeasurable hmeasS).1 h1] with ξ hξ _
      exact hξ
    · exact Filter.Eventually.of_forall fun _ h' => absurd h' hn
  have hres : ∀ i : Finset.range N, Measurable fun y : Finset.range N → Measure ℝ =>
      (y i).restrict (Icc τ T) := fun i => (measurable_restrict' hS).comp (measurable_pi_apply i)
  have hG : Measurable fun y : Finset.range N → Measure ℝ => ∑ i, (y i).restrict (Icc τ T) :=
    measurable_sum_fintype.comp (Measurable.of_eval hres)
  have hcongr : ((fun η : Measure ℝ => η.restrict (Icc τ T)) ∘
      fun ξ : ℕ → Measure ℝ => Measure.sum ξ) =ᵐ[
      Measure.infinitePi (pieceLaw h τ)]
      (fun y : Finset.range N → Measure ℝ => ∑ i, (y i).restrict (Icc τ T)) ∘
        (Finset.range N).restrict := by
    filter_upwards [hae] with ξ hξ
    ext s hs
    simp only [Function.comp_apply, sum_measure_apply, Measure.restrict_apply hs,
      Measure.sum_apply _ (hs.inter hS)]
    rw [tsum_eq_sum (s := Finset.range N) (fun n hn => ?_)]
    · rw [← Finset.sum_coe_sort (Finset.range N)]
      rfl
    · have hNn : N ≤ n := by simpa using hn
      exact measure_mono_null inter_subset_right (hξ n hNn)
  have hleft : (clockLaw h τ).map (fun η => η.restrict (Icc τ T)) =
      (Measure.pi fun i : Finset.range N => PPP ((pieceIntensity h τ i).restrict (Icc τ T))).map
        (fun y => ∑ i, y i) := by
    rw [clockLaw, Measure.map_map (measurable_restrict' hS) measurable_sum_nat,
      Measure.map_congr hcongr, ← Measure.map_map hG (Finset.measurable_restrict _),
      Measure.infinitePi_map_restrict]
    have hG' : (fun y : Finset.range N → Measure ℝ => ∑ i, (y i).restrict (Icc τ T)) =
        (fun y => ∑ i, y i) ∘ (fun y (i : Finset.range N) => (y i).restrict (Icc τ T)) := rfl
    rw [hG', ← Measure.map_map measurable_sum_fintype (Measurable.of_eval hres),
      Measure.pi_map_pi fun i => (measurable_restrict' hS).aemeasurable]
    congr 2
    funext i
    rw [pieceLaw_eq, ppp_map_restrict _ hS]
  have hfinT : IsFiniteMeasure ((volume.restrict (Icc τ T)).withDensity
      fun t => ENNReal.ofReal (h t)) := isFiniteMeasure_withDensity_ofReal (hi T hT).2
  have hA : ∀ i : Finset.range N, MeasurableSet (Ioc (τ + (i : ℕ)) (τ + (i : ℕ) + 1)) :=
    fun _ => measurableSet_Ioc
  have hdA : Pairwise (Function.onFun Disjoint
      fun i : Finset.range N => Ioc (τ + (i : ℕ)) (τ + (i : ℕ) + 1)) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    have hne : (i : ℕ) ≠ j := fun h' => hij (Subtype.ext h')
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hlt
      linarith [hxi.2, hxj.1]
    · have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast hlt
      linarith [hxj.2, hxi.1]
  have hcA : ((volume.restrict (Icc τ T)).withDensity fun t => ENNReal.ofReal (h t))
      (⋃ i : Finset.range N, Ioc (τ + (i : ℕ)) (τ + (i : ℕ) + 1))ᶜ = 0 := by
    refine withDensity_absolutelyContinuous _ _ ?_
    rw [Measure.restrict_apply (MeasurableSet.iUnion hA).compl]
    refine measure_mono_null (t := {τ}) ?_ (measure_singleton τ)
    intro x ⟨hx, hxS⟩
    by_contra hxτ
    have hpos : 0 < x - τ := by
      rcases eq_or_lt_of_le hxS.1 with h' | h'
      · exact absurd h'.symm hxτ
      · linarith
    apply hx
    rw [mem_iUnion]
    have hc1 : 1 ≤ ⌈x - τ⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hpos).ne'
    have hcN : ⌈x - τ⌉₊ ≤ N := by rw [hN]; exact Nat.ceil_mono (by linarith [hxS.2])
    refine ⟨⟨⌈x - τ⌉₊ - 1, Finset.mem_range.2 (by omega)⟩, ?_⟩
    have hcast : ((⌈x - τ⌉₊ - 1 : ℕ) : ℝ) = (⌈x - τ⌉₊ : ℝ) - 1 := by
      rw [Nat.cast_sub hc1, Nat.cast_one]
    simp only [mem_Ioc, hcast]
    constructor
    · linarith [Nat.ceil_lt_add_one hpos.le]
    · linarith [Nat.le_ceil (x - τ)]
  have hright : windowLaw h τ T (hi T hT) =
      (Measure.pi fun i : Finset.range N => PPP (((volume.restrict (Icc τ T)).withDensity
        fun t => ENNReal.ofReal (h t)).restrict (Ioc (τ + (i : ℕ)) (τ + (i : ℕ) + 1)))).map
        (fun y => ∑ i, y i) := by
    rw [windowLaw]
    exact ppp_eq_map_sum _ _ hA hdA hcA
  rw [hleft, hright]
  congr 2
  funext i
  apply ppp_congr
  rw [pieceIntensity, restrict_withDensity hS, restrict_withDensity (hA i),
    Measure.restrict_restrict hS, Measure.restrict_restrict (hA i), inter_comm]

/-! ### First events -/

open ProbabilityTheory.IntegratedHazardClock (isFiniteMeasure_epochIntensity)

private theorem intervalIntegrable_of_integrableOn {h : ℝ → ℝ} {τ : ℝ}
    (hi : ∀ T', τ ≤ T' → IntegrableOn h (Icc τ T')) :
    ∀ s ≥ τ, IntervalIntegrable h volume τ s := fun s hs =>
  (intervalIntegrable_iff_integrableOn_Icc_of_le hs).2 (hi s hs)

-- No point of the clock in `[τ, t]` has the probability `exp (-∫ s in τ..t, h s)`.
private theorem clockLaw_window_zero (h : ℝ → ℝ) (τ t : ℝ) (ht : τ ≤ t)
    (hp : ∀ s ≥ τ, 0 ≤ h s) (hi : ∀ T', τ ≤ T' → IntegrableOn h (Icc τ T')) :
    clockLaw h τ {η | η (Icc τ t) = 0} = ENNReal.ofReal (survival h τ t) := by
  have hii := intervalIntegrable_of_integrableOn hi
  have hm : MeasurableSet {ζ : Measure ℝ | ζ univ = 0} :=
    (Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton 0)
  have hpre : {η : Measure ℝ | η (Icc τ t) = 0} =
      (fun η : Measure ℝ => η.restrict (Icc τ t)) ⁻¹' {ζ | ζ univ = 0} := by
    ext η
    simp
  have hfin := isFiniteMeasure_epochIntensity (hii t ht)
  have hfinW : IsFiniteMeasure ((volume.restrict (Icc τ t)).withDensity
      fun t => ENNReal.ofReal (h t)) := isFiniteMeasure_withDensity_ofReal (hi t ht).2
  have hwin : windowLaw h τ t (hi t ht) = PPP (epochIntensity h τ t) := by
    rw [windowLaw]
    apply ppp_congr
    rw [epochIntensity, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rw [hpre, ← Measure.map_apply (measurable_restrict' measurableSet_Icc) hm,
    clockLaw_map_restrict h τ t ht hi, hwin]
  have key := poisson_zero_eq_wait_tail hp hii ht
  simp only at key
  rw [key, volume_wait_gt hp hii ht]

private theorem tendsto_survival_seq {h : ℝ → ℝ} {τ w : ℝ} (hw : 0 ≤ w)
    (hi : ∀ T', τ ≤ T' → IntegrableOn h (Icc τ T')) :
    Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (survival h τ (τ + w + 1 / ((n : ℝ) + 1))))
      Filter.atTop (nhds (ENNReal.ofReal (survival h τ (τ + w)))) := by
  have hint : IntegrableOn h (uIcc τ (τ + w + 1)) := by
    rw [uIcc_of_le (by linarith)]
    exact hi _ (by linarith)
  have hc := intervalIntegral.continuousOn_primitive_interval hint
  rw [uIcc_of_le (by linarith)] at hc
  have hseq : Filter.Tendsto (fun n : ℕ => τ + w + 1 / ((n : ℝ) + 1)) Filter.atTop
      (nhdsWithin (τ + w) (Icc τ (τ + w + 1))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.Eventually.of_forall fun n => ⟨?_, ?_⟩⟩
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (τ + w)
    · have : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · have : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
      linarith
  have hlim := (hc (τ + w) ⟨by linarith, by linarith⟩).tendsto.comp hseq
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlim.neg
  simpa only [survival, Function.comp_def] using ENNReal.tendsto_ofReal hexp

private theorem ofReal_lt_firstWaiting_iff (τ : ℝ) (η : Measure ℝ) {w : ℝ} (hw : 0 ≤ w) :
    ENNReal.ofReal w < firstWaiting τ η ↔
      ∃ n : ℕ, η (Icc τ (τ + w + 1 / ((n : ℝ) + 1))) = 0 := by
  constructor
  · intro hlt
    by_contra hne
    simp only [not_exists] at hne
    have htend : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (w + 1 / ((n : ℝ) + 1)))
        Filter.atTop (nhds (ENNReal.ofReal w)) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add w
      simpa using ENNReal.tendsto_ofReal this
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hlt)).exists
    have hmem : ENNReal.ofReal (w + 1 / ((n : ℝ) + 1)) ∈ {v | ∃ t : ℝ, τ ≤ t ∧
        v = ENNReal.ofReal (t - τ) ∧ η (Icc τ t) ≠ 0} := by
      refine ⟨τ + w + 1 / ((n : ℝ) + 1), ?_, ?_, hne n⟩
      · have : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
        linarith
      · congr 1
        ring
    exact absurd (sInf_le hmem) (not_le.2 hn)
  · rintro ⟨n, hn⟩
    have hδ : 0 < 1 / ((n : ℝ) + 1) := by positivity
    calc ENNReal.ofReal w < ENNReal.ofReal (w + 1 / ((n : ℝ) + 1)) :=
          (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
      _ ≤ firstWaiting τ η := by
          refine le_sInf ?_
          rintro v ⟨t, -, rfl, hηt⟩
          refine ENNReal.ofReal_le_ofReal ?_
          by_contra hlt
          rw [not_le] at hlt
          exact hηt (measure_mono_null (Icc_subset_Icc_right (by linarith)) hn)

private theorem measurable_firstWaiting (τ : ℝ) : Measurable (firstWaiting τ) := by
  refine measurable_of_Ioi fun x => ?_
  rcases eq_top_or_lt_top x with rfl | hx
  · simp
  · rw [← ENNReal.ofReal_toReal hx.ne]
    have hset : firstWaiting τ ⁻¹' Ioi (ENNReal.ofReal x.toReal) =
        ⋃ n : ℕ, {η : Measure ℝ | η (Icc τ (τ + x.toReal + 1 / ((n : ℝ) + 1))) = 0} := by
      ext η
      simp only [mem_preimage, mem_Ioi, mem_iUnion]
      exact ofReal_lt_firstWaiting_iff τ η ENNReal.toReal_nonneg
    rw [hset]
    exact MeasurableSet.iUnion fun n =>
      (Measure.measurable_coe measurableSet_Icc) (measurableSet_singleton 0)

-- The elapsed wait from `τ` to the first point of a clock (`∞` if it has none) has the law of the
-- inverse-transform wait.
private theorem clockLaw_map_firstWaiting (h : ℝ → ℝ) (τ : ℝ) (hp : ∀ s ≥ τ, 0 ≤ h s)
    (hi : ∀ T', τ ≤ T' → IntegrableOn h (Icc τ T')) :
    (clockLaw h τ).map (firstWaiting τ) = volume.map (wait h τ) := by
  have hii := intervalIntegrable_of_integrableOn hi
  have hm := measurable_firstWaiting τ
  refine ext_of_generate_finite (range Ioi) ?_ isPiSystem_Ioi ?_ (by simp)
  · rw [BorelSpace.measurable_eq (α := ℝ≥0∞), borel_eq_generateFrom_Ioi]
  · rintro _ ⟨x, rfl⟩
    rw [Measure.map_apply hm measurableSet_Ioi,
      Measure.map_apply (measurable_wait h τ) measurableSet_Ioi]
    rcases eq_top_or_lt_top x with rfl | hx
    · simp
    · obtain ⟨w, hw, rfl⟩ : ∃ w : ℝ, 0 ≤ w ∧ x = ENNReal.ofReal w :=
        ⟨x.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hx.ne).symm⟩
      have hR : volume (wait h τ ⁻¹' Ioi (ENNReal.ofReal w)) =
          ENNReal.ofReal (survival h τ (τ + w)) := by
        have h1 := volume_wait_gt hp hii (show τ ≤ τ + w by linarith)
        rw [add_sub_cancel_left] at h1
        exact h1
      rw [hR]
      have hset : firstWaiting τ ⁻¹' Ioi (ENNReal.ofReal w) =
          ⋃ n : ℕ, {η : Measure ℝ | η (Icc τ (τ + w + 1 / ((n : ℝ) + 1))) = 0} := by
        ext η
        simp only [mem_preimage, mem_Ioi, mem_iUnion]
        exact ofReal_lt_firstWaiting_iff τ η hw
      rw [hset]
      have hmono : Monotone fun n : ℕ =>
          {η : Measure ℝ | η (Icc τ (τ + w + 1 / ((n : ℝ) + 1))) = 0} := by
        intro n k hnk η hη
        refine measure_mono_null (Icc_subset_Icc_right ?_) hη
        have hnk' : (n : ℝ) ≤ k := Nat.cast_le.2 hnk
        have : 1 / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith
      have hlim := tendsto_measure_iUnion_atTop (μ := clockLaw h τ) hmono
      have hval : ∀ n : ℕ,
          clockLaw h τ {η : Measure ℝ | η (Icc τ (τ + w + 1 / ((n : ℝ) + 1))) = 0} =
            ENNReal.ofReal (survival h τ (τ + w + 1 / ((n : ℝ) + 1))) := fun n =>
        clockLaw_window_zero h τ _ (by
          have : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
          linarith) hp hi
      simp only [Function.comp_def, hval] at hlim
      exact tendsto_nhds_unique hlim (tendsto_survival_seq hw hi)

-- The finite inverse-transform waits have the density `h (τ + w) exp (-∫ s in τ..τ + w, h s)`.
private theorem finiteWaitingLaw_wait (h : ℝ → ℝ) (τ : ℝ) (hp : ∀ s ≥ τ, 0 ≤ h s)
    (hi : ∀ T', τ ≤ T' → IntegrableOn h (Icc τ T')) :
    finiteWaitingLaw (volume.map (wait h τ)) = volume.withDensity (fun w =>
      if 0 ≤ w then ENNReal.ofReal (waitingDensity h τ w) else 0) := by
  have hii := intervalIntegrable_of_integrableOn hi
  have hfin : IsFiniteMeasure (finiteWaitingLaw (volume.map (wait h τ))) := by
    unfold finiteWaitingLaw
    infer_instance
  refine Measure.ext_of_Iic _ _ fun a => ?_
  have hmt : MeasurableSet {w : ℝ≥0∞ | w ≠ ∞} := (measurableSet_singleton ∞).compl
  rw [finiteWaitingLaw, Measure.map_apply ENNReal.measurable_toReal measurableSet_Iic,
    Measure.restrict_apply (ENNReal.measurable_toReal measurableSet_Iic),
    Measure.map_apply (measurable_wait h τ)
      ((ENNReal.measurable_toReal measurableSet_Iic).inter hmt),
    withDensity_apply _ measurableSet_Iic]
  rcases lt_or_ge a 0 with ha | ha
  · have hempty : ENNReal.toReal ⁻¹' Iic a ∩ {w : ℝ≥0∞ | w ≠ ∞} = ∅ := by
      ext v
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_and]
      intro hv
      linarith [ENNReal.toReal_nonneg (a := v)]
    rw [hempty, preimage_empty, measure_empty]
    symm
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    split_ifs with hx0
    · exact absurd hx0 (not_le.2 (lt_of_le_of_lt (mem_Iic.1 hx) ha))
    · rfl
  · have hset : ENNReal.toReal ⁻¹' Iic a ∩ {w : ℝ≥0∞ | w ≠ ∞} = Iic (ENNReal.ofReal a) := by
      ext v
      simp only [mem_inter_iff, mem_preimage, mem_Iic]
      constructor
      · rintro ⟨hv, hvt⟩
        exact (ENNReal.le_ofReal_iff_toReal_le hvt ha).2 hv
      · intro hv
        have hvt : v ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv
        exact ⟨(ENNReal.le_ofReal_iff_toReal_le hvt ha).1 hv, hvt⟩
    have hcompl : wait h τ ⁻¹' Iic (ENNReal.ofReal a) =
        (wait h τ ⁻¹' Ioi (ENNReal.ofReal a))ᶜ := by
      ext u
      simp
    have hsurv : 0 ≤ survival h τ (τ + a) := (Real.exp_pos _).le
    have hgt : volume (wait h τ ⁻¹' Ioi (ENNReal.ofReal a)) =
        ENNReal.ofReal (survival h τ (τ + a)) := by
      have h1 := volume_wait_gt hp hii (show τ ≤ τ + a by linarith)
      rw [add_sub_cancel_left] at h1
      exact h1
    rw [hset, hcompl, prob_compl_eq_one_sub ((measurable_wait h τ) measurableSet_Ioi), hgt]
    have hsc : ContinuousOn (survival h τ) (Icc τ (τ + a)) := by
      have hc := intervalIntegral.continuousOn_primitive_interval (μ := volume)
        (show IntegrableOn h (uIcc τ (τ + a)) by
          rw [uIcc_of_le (by linarith)]
          exact hi _ (by linarith))
      rw [uIcc_of_le (by linarith)] at hc
      exact Real.continuous_exp.comp_continuousOn hc.neg
    have hed : IntervalIntegrable (eventDensity h τ) volume τ (τ + a) := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
      exact (hi _ (by linarith)).mul_continuousOn hsc isCompact_Icc
    have hwd : IntervalIntegrable (fun x => waitingDensity h τ x) volume 0 a := by
      have := hed.comp_add_left τ
      simpa [waitingDensity, eventDensity, survival] using this
    have hint : IntegrableOn (fun x => waitingDensity h τ x) (Icc 0 a) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ha).1 hwd
    have hnn : 0 ≤ᵐ[volume.restrict (Icc 0 a)] fun x => waitingDensity h τ x := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact mul_nonneg (hp _ (by linarith [hx.1])) (Real.exp_pos _).le
    have hrhs : ∫⁻ x in Iic a, (if 0 ≤ x then ENNReal.ofReal (waitingDensity h τ x) else 0) =
        ∫⁻ x in Icc 0 a, ENNReal.ofReal (waitingDensity h τ x) := by
      have hind : (fun x : ℝ => if 0 ≤ x then ENNReal.ofReal (waitingDensity h τ x) else 0) =
          (Ici 0).indicator fun x => ENNReal.ofReal (waitingDensity h τ x) := by
        funext x
        simp [Set.indicator, mem_Ici]
      rw [hind, lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
        Ici_inter_Iic]
    have hsub : (∫ x in (0 : ℝ)..a, waitingDensity h τ x) = 1 - survival h τ (τ + a) := by
      have h1 := intervalIntegral.integral_comp_add_left (a := 0) (b := a)
        (f := eventDensity h τ) τ
      rw [add_zero] at h1
      have h2 : (∫ x in (0 : ℝ)..a, waitingDensity h τ x) =
          ∫ x in τ..τ + a, eventDensity h τ x := h1
      rw [h2]
      exact integral_mul_exp_neg_integral (hii _ (by linarith))
    rw [hrhs, ← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ha, hsub, ENNReal.ofReal_sub _ hsurv, ENNReal.ofReal_one]

/-! ### The family of clock laws -/

/-- Backward migration with prescribed time-dependent effective sizes, in the units where
two lineages coalesce at rate `1 / ν`. The returned family supplies independent non-homogeneous
Poisson clocks for every fixed lineage configuration and starting time. Its finite-window laws
use the finite-intensity Poisson construction, and its first-event laws agree with independent
continuous-uniform hazard inversion. For `l = fun _ => 2`, a coalescence clock has density
`(1 / ν k t) * exp (-∫ x in 0..t, 1 / ν k x)` at `τ = 0`. For `l = fun _ => 1`, a migration
clock has rate `m j k t * ν j t / ν k t` and that rate times its integrated-hazard survival.
The next event minimizes the waiting times. Affine inputs give the rational rate, its affine
plus reciprocal decomposition, or a polynomial of degree at most two for a constant denominator,
with the displayed closed-form integrals. Splitting a population preserves the aggregate flow
and allocates immigrants proportionally to daughter sizes.

Measurability and local integrability of the nonnegative rates make the finite-window intensities
finite and the cumulative hazards continuous. No finite total hazard or strictly increasing
hazard is assumed: finite-time densities may be defective, `∞` records no event, and inversion
selects the earliest solution. The process laws are required only for `τ ≥ 0`.

The construction uses neither `hνmeas` nor `hmmeas`: the window integrability `hloc`
already supplies the measurability it needs.

Source: J. Heled, D. Bryant and A. J. Drummond, "Simulating gene trees under the multispecies
coalescent and time-dependent migration", BMC Evolutionary Biology 13 (2013), 44, Methods,
Equations 1–5 and the multispecies extension, https://doi.org/10.1186/1471-2148-13-44. -/
noncomputable def backwardMigrationRates (K : Type*) [Fintype K] [DecidableEq K]
    (ν : K → ℝ → ℝ) (m : K → K → ℝ → ℝ)
    (hν : ∀ k t, 0 ≤ t → 0 < ν k t)
    (hm : ∀ k j t, 0 ≤ t → 0 ≤ m k j t)
    (hνmeas : ∀ k, Measurable (ν k))
    (hmmeas : ∀ k j, Measurable (m k j))
    (hloc : ∀ (l : K → ℕ) (e : Channel K) (τ T : ℝ), 0 ≤ τ → τ ≤ T →
      IntegrableOn (eventRate ν m l e) (Icc τ T)) :
    {P : (K → ℕ) → ℝ → Measure (Channel K → Measure ℝ) //
      (∀ (l : K → ℕ) (τ : ℝ) (hτ : 0 ≤ τ),
        IsProbabilityMeasure (P l τ) ∧
        iIndepFun (fun e η => η e) (P l τ) ∧
        (∀ T (hT : τ ≤ T),
          (P l τ).map (fun η e => (η e).restrict (Icc τ T)) =
            Measure.pi (fun e => windowLaw (eventRate ν m l e) τ T (hloc l e τ T hτ hT))) ∧
        (∀ᵐ η ∂P l τ, ∀ e, η e (Iio τ) = 0) ∧
        (P l τ).map (fun η e => firstWaiting τ (η e)) =
          (noiseLaw K).map (fun u e => inverseWaiting (eventRate ν m l e) τ (u e)) ∧
        (∀ e,
          let h := eventRate ν m l e
          let μ := (P l τ).map (fun η => firstWaiting τ (η e))
          finiteWaitingLaw μ = volume.withDensity (fun w =>
            if 0 ≤ w then ENNReal.ofReal (waitingDensity h τ w) else 0) ∧
          (∀ w : ℝ, 0 ≤ w →
            μ {v | ENNReal.ofReal w < v} = ENNReal.ofReal (Real.exp (-(∫ s in τ..τ + w, h s)))) ∧
          (∀ u : unitInterval, 0 < (u : ℝ) → (u : ℝ) < 1 →
            (∀ w : ℝ, 0 ≤ w → inverseWaiting h τ u = ENNReal.ofReal w →
              (∫ s in τ..τ + w, h s) = -Real.log (1 - (u : ℝ))) ∧
            (inverseWaiting h τ u = ∞ ↔
              ¬∃ w : ℝ, 0 ≤ w ∧ -Real.log (1 - (u : ℝ)) ≤ ∫ s in τ..τ + w, h s))) ∧
        (∀ u : Channel K → unitInterval,
          let w := fun e => inverseWaiting (eventRate ν m l e) τ (u e)
          match nextEvent w with
          | none => ∀ e, w e = ∞
          | some e => w e = nextWaiting w ∧ w e < ∞ ∧ ∀ j, w e ≤ w j)) ∧
      iIndepFun (fun e u => (u e : ℝ)) (noiseLaw K) ∧
      (∀ e : Channel K, HasLaw (fun u => (u e : ℝ))
        (volume.restrict (Ioo (0 : ℝ) 1)) (noiseLaw K)) ∧
      (∀ (k j : K) (a₁ b₁ a₂ b₂ a₃ b₃ L R : ℝ),
        (∀ t ∈ Icc L R, m j k t = a₁ + b₁ * t ∧
          ν j t = a₂ + b₂ * t ∧ ν k t = a₃ + b₃ * t) →
        ∀ t ∈ Icc L R, backwardRate ν m k j t = linearMigrationRate a₁ b₁ a₂ b₂ a₃ b₃ t) ∧
      (∀ (a₁ b₁ a₂ b₂ a₃ b₃ L R : ℝ), L < R →
        (∀ t ∈ Icc L R, 0 < a₃ + b₃ * t) →
        let f := linearMigrationRate a₁ b₁ a₂ b₂ a₃ b₃
        (b₃ ≠ 0 → ∃ c₀ c₁ c₂ : ℝ,
          (∀ t ∈ Icc L R, f t = c₀ + c₁ * t + c₂ / (a₃ + b₃ * t)) ∧
          (∀ s ∈ Icc L R, ∀ t ∈ Icc L R,
            (∫ x in s..t, f x) = c₀ * (t - s) + c₁ / 2 * (t ^ 2 - s ^ 2) +
              c₂ / b₃ * Real.log ((a₃ + b₃ * t) / (a₃ + b₃ * s)))) ∧
        (b₃ = 0 →
          let q := constantSizePolynomial a₁ b₁ a₂ b₂ a₃
          (∀ t ∈ Icc L R, f t = q.eval t) ∧ q.natDegree ≤ 2 ∧
          (b₁ * b₂ ≠ 0 → q.natDegree = 2) ∧
          (∀ s ∈ Icc L R, ∀ t ∈ Icc L R,
            (∫ x in s..t, f x) = a₁ * a₂ / a₃ * (t - s) +
              (a₁ * b₂ + b₁ * a₂) / (2 * a₃) * (t ^ 2 - s ^ 2) +
              b₁ * b₂ / (3 * a₃) * (t ^ 3 - s ^ 3)))) ∧
      (∀ νA νB₁ νB₂ mAB mBA : ℝ, 0 < νA → 0 < νB₁ → 0 < νB₂ →
        0 ≤ mAB → 0 ≤ mBA →
        let νB := νB₁ + νB₂
        let F₁ := daughterFlow νA mAB νB₁ νB
        let F₂ := daughterFlow νA mAB νB₂ νB
        F₁ + F₂ = mAB * νA ∧
        F₁ / νB₁ = mAB * νA / νB ∧ F₂ / νB₂ = mAB * νA / νB ∧
        mBA * νB₁ / νA + mBA * νB₂ / νA = mBA * νB / νA)} := by
  clear hνmeas hmmeas
  exact ⟨fun l τ => Measure.pi fun e => clockLaw (eventRate ν m l e) τ, by
    refine ⟨fun l τ hτ => ?_, iIndepFun_noiseLaw K, hasLaw_noiseLaw K,
      fun k j a₁ b₁ a₂ b₂ a₃ b₃ L R h =>
        backwardRate_eq_linearMigrationRate ν m k j a₁ b₁ a₂ b₂ a₃ b₃ L R h,
      fun a₁ b₁ a₂ b₂ a₃ b₃ L R hLR hpos =>
        linearMigrationRate_closedForm a₁ b₁ a₂ b₂ a₃ b₃ L R hLR hpos,
      fun νA νB₁ νB₂ mAB mBA hA h₁ h₂ _ _ => daughterFlow_split νA νB₁ νB₂ mAB mBA hA h₁ h₂⟩
    beta_reduce
    have hp : ∀ e, ∀ s ≥ τ, 0 ≤ eventRate ν m l e s := fun e s hs =>
      eventRate_nonneg (fun i => hν i s (hτ.trans hs)) (fun i j => hm i j s (hτ.trans hs)) l e
    have hi : ∀ e, ∀ T', τ ≤ T' → IntegrableOn (eventRate ν m l e) (Icc τ T') :=
      fun e T' hT' => hloc l e τ T' hτ hT'
    have hlaw : ∀ e, (Measure.pi fun e => clockLaw (eventRate ν m l e) τ).map
        (fun η => firstWaiting τ (η e)) = volume.map (wait (eventRate ν m l e) τ) := by
      intro e
      have h1 := Measure.map_map (μ := Measure.pi fun e => clockLaw (eventRate ν m l e) τ)
        (measurable_firstWaiting τ)
        (measurePreserving_eval (fun e => clockLaw (eventRate ν m l e) τ) e).measurable
      rw [(measurePreserving_eval (fun e => clockLaw (eventRate ν m l e) τ) e).map_eq] at h1
      exact h1.symm.trans (clockLaw_map_firstWaiting _ τ (hp e) (hi e))
    refine ⟨inferInstance, iIndepFun_pi (X := fun _ (η : Measure ℝ) => η)
      fun _ => aemeasurable_id, fun T hT => ?_, ?_, ?_, fun e => ?_, fun u => ?_⟩
    · rw [Measure.pi_map_pi fun e => (measurable_restrict' measurableSet_Icc).aemeasurable]
      congr 1
      funext e
      exact clockLaw_map_restrict _ τ T hT (hi e)
    · rw [ae_all_iff]
      intro e
      have hmeas : MeasurableSet {η : Measure ℝ | η (Iio τ) = 0} :=
        (Measure.measurable_coe measurableSet_Iio) (measurableSet_singleton 0)
      have h1 := clockLaw_ae_Iio (eventRate ν m l e) τ (hi e)
      have h2 : ∀ᵐ η ∂(Measure.pi fun e => clockLaw (eventRate ν m l e) τ).map
          (Function.eval e), η (Iio τ) = 0 := by
        rwa [(measurePreserving_eval (fun e => clockLaw (eventRate ν m l e) τ) e).map_eq]
      exact (ae_map_iff (measurePreserving_eval
        (fun e => clockLaw (eventRate ν m l e) τ) e).measurable.aemeasurable hmeas).1 h2
    · rw [Measure.pi_map_pi fun e => (measurable_firstWaiting τ).aemeasurable]
      unfold noiseLaw
      rw [Measure.pi_map_pi fun e => aemeasurable_inverseWaiting (eventRate ν m l e) τ]
      congr 1
      funext e
      rw [clockLaw_map_firstWaiting _ τ (hp e) (hi e),
        Measure.map_congr (inverseWaiting_ae_eq_wait (eventRate ν m l e) τ)]
    · dsimp only
      rw [hlaw e]
      refine ⟨finiteWaitingLaw_wait _ τ (hp e) (hi e), fun w hw => ?_,
        fun u hu0 hu1 => ⟨fun w hw hiw => ?_, ?_⟩⟩
      · have hs : MeasurableSet {v : ℝ≥0∞ | ENNReal.ofReal w < v} := measurableSet_Ioi
        rw [Measure.map_apply (measurable_wait _ τ) hs]
        have h1 := volume_wait_gt (hp e) (intervalIntegrable_of_integrableOn (hi e))
          (show τ ≤ τ + w by linarith)
        rw [add_sub_cancel_left] at h1
        exact h1
      · rw [inverseWaiting_eq_wait _ τ hu0 hu1] at hiw
        have h1 := integral_at_wait (hp e) (intervalIntegrable_of_integrableOn (hi e)) u
          (by rw [hiw]; exact ENNReal.ofReal_ne_top)
        rwa [hiw, ENNReal.toReal_ofReal hw] at h1
      · unfold inverseWaiting
        rw [ite_eq_left ⟨hu0, hu1⟩, sInf_eq_top]
        constructor
        · rintro hall ⟨w, hw, hc⟩
          exact ENNReal.ofReal_ne_top (hall _ ⟨w, hw, rfl, hc⟩)
        · rintro hne v ⟨w, hw, rfl, hc⟩
          exact absurd ⟨w, hw, hc⟩ hne
    · intro w
      exact nextEvent_spec w⟩

end WantedExt.Biology.BackwardMigrationRatesWanted

end
