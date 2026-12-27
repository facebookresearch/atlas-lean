/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.Probability.Configuration.ProductMeasure
public import MathlibExt.Probability.Statistics.Identifiability
import MathlibExt.Probability.Configuration.CylinderDeriv

/-!
# One light, two switches: identifying Bernoulli probabilities

Two independent switches are on with probabilities `p` and `q`, and a light is on exactly when
both switches are. The law of the light determines the product `p q`, and two parameters give
the same law of the light exactly when their products agree. The law of the first switch
together with the light determines `p`, and also `q` when `p > 0`; at `p = 0` this record is
constant.

## Main results

* `MathlibExt.Probability.Statistics.one_light_two_switches_identification`: the three
  identification statements.

## References

* [Durham University, *Probability 1* (Chapter 3, §§3.1 and 3.3)][durham-probability1]
  (not read; unverified).
* [University of Western Ontario, *Statistics 3858: Statistical Models, Parameter Space and
  Identifiability* (Definitions 1 and 2, pp. 1 and 5)][uwo-ss3858-identifiability] (not read;
  unverified).
* [Diana Cole, *Identifiability* (§§1.1 and 1.3–1.4, slides 5 and 8–10)][cole-identifiability]
  (not read; unverified).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MathlibExt.Probability.Statistics

/-- A probability measure on `Bool` is determined by its mass at `true`. -/
private theorem measure_bool_ext {μ ν : Measure Bool} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : μ {true} = ν {true}) : μ = ν := by
  have hc : ({true}ᶜ : Set Bool) = {false} := by
    ext b
    cases b <;> simp
  have hf : μ {false} = ν {false} := by
    rw [← hc, prob_compl_eq_one_sub (measurableSet_singleton _),
      prob_compl_eq_one_sub (measurableSet_singleton _), h]
  refine Measure.ext_iff_singleton.mpr fun b => ?_
  cases b
  · exact hf
  · exact h

/-- Both switches of an independent pair with Bernoulli laws `p` and `q` are on with
probability `p q`, so the light has the Bernoulli law `p q`. -/
private theorem map_and_eq_bernoulliMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p q : ℝ≥0} (hp : p ≤ 1) (hq : q ≤ 1) {S : Fin 2 → Ω → Bool}
    (hS : iIndepFun S P) (hA : HasLaw (S 0) (StatMech.bernoulliMeasure p hp) P)
    (hB : HasLaw (S 1) (StatMech.bernoulliMeasure q hq) P) :
    P.map (fun ω => S 0 ω && S 1 ω) =
      StatMech.bernoulliMeasure (p * q) (mul_le_one' hp hq) := by
  have hmeas : ∀ i, AEMeasurable (S i) P := by
    intro i
    fin_cases i
    · exact hA.aemeasurable
    · exact hB.aemeasurable
  have hY : AEMeasurable (fun ω => S 0 ω && S 1 ω) P :=
    (measurable_of_countable fun x : Bool × Bool => x.1 && x.2).comp_aemeasurable
      (hA.aemeasurable.prodMk hB.aemeasurable)
  apply measure_bool_ext
  rw [Measure.map_apply_of_aemeasurable hY (measurableSet_singleton _),
    StatMech.bernoulliMeasure_apply_true]
  have hset : (fun ω => S 0 ω && S 1 ω) ⁻¹' {true} =
      (fun ω i => S i ω) ⁻¹' Set.univ.pi fun _ => {true} := by
    ext ω
    simp [Fin.forall_fin_two]
  rw [hset, ← Measure.map_apply_of_aemeasurable (AEMeasurable.of_eval hmeas)
      (MeasurableSet.univ_pi fun _ => measurableSet_singleton _),
    hS.map_fun_eq_pi_map hmeas, Measure.pi_pi, Fin.prod_univ_two, hA.map_eq, hB.map_eq,
    StatMech.bernoulliMeasure_apply_true, StatMech.bernoulliMeasure_apply_true]
  push_cast
  rfl

/-- **One light, two switches: identifying Bernoulli probabilities.** For each parameter `θ` of
a statistical model with laws `P θ` on a sample space `Ω`, let the two switches `A = S 0` and
`B = S 1` be independent Bernoulli variables with values in `Bool`, on (`true`) with success
probabilities `p θ` and `q θ` in `[0, 1]`, and let the light be `Y = A B`, here `S 0 && S 1`.
Then observing only `Y` identifies `p q` (`IsIdentifiedBy`): two parameters give the same law of
`Y` exactly when their products `p q` agree. Observing `(A, Y)` identifies `p` everywhere, and
the pair `(p, q)` on `p > 0`: if `p > 0` at one parameter and two parameters give the same law of
`(A, Y)`, they have the same `p` and the same `q`. At `p = 0` the joint record `(A, Y)` is
constant, equal to `(false, false)` almost surely, for every `q`.

Source: derived here for this example. Independence of events is as in [Durham University,
*Probability 1* (Chapter 3, §3.3)][durham-probability1] (not read; unverified); identifiability,
whether distinct parameters give distinct laws, is as in [University of Western Ontario,
*Statistics 3858: Statistical Models, Parameter Space and Identifiability* (Definition 2,
p. 5)][uwo-ss3858-identifiability] (not read; unverified); and the product-only
parameterization is as in [Diana Cole, *Identifiability* (§§1.1 and 1.3–1.4, slides 5 and
8–10)][cole-identifiability] (not read; unverified). -/
theorem one_light_two_switches_identification {Θ Ω : Type*} [MeasurableSpace Ω]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)] (p q : Θ → ℝ≥0)
    (hp : ∀ θ, p θ ≤ 1) (hq : ∀ θ, q θ ≤ 1) (S : Fin 2 → Ω → Bool)
    (hS : ∀ θ, iIndepFun S (P θ))
    (hA : ∀ θ, HasLaw (S 0) (StatMech.bernoulliMeasure (p θ) (hp θ)) (P θ))
    (hB : ∀ θ, HasLaw (S 1) (StatMech.bernoulliMeasure (q θ) (hq θ)) (P θ)) :
    let lightLaw : Θ → Measure Bool := fun θ => (P θ).map fun ω => S 0 ω && S 1 ω
    let recordLaw : Θ → Measure (Bool × Bool) :=
      fun θ => (P θ).map fun ω => (S 0 ω, S 0 ω && S 1 ω)
    (∀ θ θ', lightLaw θ = lightLaw θ' ↔ (p θ : ℝ) * q θ = p θ' * q θ') ∧
      IsIdentifiedBy lightLaw (fun θ => (p θ : ℝ) * q θ) ∧
      IsIdentifiedBy recordLaw (fun θ => (p θ : ℝ)) ∧
      (∀ θ θ', 0 < p θ → recordLaw θ = recordLaw θ' → p θ = p θ' ∧ q θ = q θ') ∧
      ∀ θ, p θ = 0 → recordLaw θ = Measure.dirac (false, false) := by
  intro lightLaw recordLaw
  have hlight (θ : Θ) : lightLaw θ =
      StatMech.bernoulliMeasure (p θ * q θ) (mul_le_one' (hp θ) (hq θ)) :=
    map_and_eq_bernoulliMeasure (hp θ) (hq θ) (hS θ) (hA θ) (hB θ)
  have hY (θ : Θ) : AEMeasurable (fun ω => S 0 ω && S 1 ω) (P θ) :=
    (measurable_of_countable fun x : Bool × Bool => x.1 && x.2).comp_aemeasurable
      ((hA θ).aemeasurable.prodMk (hB θ).aemeasurable)
  have hR (θ : Θ) : AEMeasurable (fun ω => (S 0 ω, S 0 ω && S 1 ω)) (P θ) :=
    (hA θ).aemeasurable.prodMk (hY θ)
  have hfst (θ : Θ) : (recordLaw θ).map Prod.fst =
      StatMech.bernoulliMeasure (p θ) (hp θ) := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hR θ)]
    exact (hA θ).map_eq
  have hsnd (θ : Θ) : (recordLaw θ).map Prod.snd = lightLaw θ :=
    AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hR θ)
  have hlight_iff (θ θ' : Θ) : lightLaw θ = lightLaw θ' ↔ p θ * q θ = p θ' * q θ' := by
    rw [hlight, hlight]
    exact ⟨fun h => by
      simpa [← ENNReal.coe_mul] using congrArg (fun μ : Measure Bool => μ {true}) h,
      fun h => by simp [h]⟩
  have hp_eq (θ θ' : Θ) (h : recordLaw θ = recordLaw θ') : p θ = p θ' := by
    have h' := congrArg (Measure.map Prod.fst) h
    rw [hfst, hfst] at h'
    simpa using congrArg (fun μ : Measure Bool => μ {true}) h'
  have hpq_eq (θ θ' : Θ) (h : recordLaw θ = recordLaw θ') : p θ * q θ = p θ' * q θ' := by
    have h' := congrArg (Measure.map Prod.snd) h
    rw [hsnd, hsnd] at h'
    exact (hlight_iff θ θ').mp h'
  have hlight_iff_real (θ θ' : Θ) :
      lightLaw θ = lightLaw θ' ↔ (p θ : ℝ) * q θ = p θ' * q θ' := by
    rw [hlight_iff]
    exact ⟨fun h => by exact_mod_cast congrArg NNReal.toReal h,
      fun h => NNReal.coe_injective (by push_cast; exact h)⟩
  refine ⟨hlight_iff_real, fun θ θ' h => (hlight_iff_real θ θ').mp h,
    fun θ θ' h => congrArg NNReal.toReal (hp_eq θ θ' h), fun θ θ' hpos h => ?_,
    fun θ h0 => ?_⟩
  · have hpp := hp_eq θ θ' h
    refine ⟨hpp, ?_⟩
    have hprod := hpq_eq θ θ' h
    rw [hpp] at hprod
    exact mul_left_cancel₀ (hpp ▸ hpos).ne' hprod
  · have hA0 : ∀ᵐ ω ∂(P θ), S 0 ω = false := by
      rw [ae_iff]
      have hset : {ω | ¬ S 0 ω = false} = S 0 ⁻¹' {true} := by
        ext ω
        simp
      rw [hset, ← Measure.map_apply_of_aemeasurable (hA θ).aemeasurable
        (measurableSet_singleton _), (hA θ).map_eq, StatMech.bernoulliMeasure_apply_true, h0]
      simp
    have hconst : (fun ω => (S 0 ω, S 0 ω && S 1 ω)) =ᵐ[P θ] fun _ => (false, false) := by
      filter_upwards [hA0] with ω hω
      simp [hω]
    change (P θ).map (fun ω => (S 0 ω, S 0 ω && S 1 ω)) = _
    rw [Measure.map_congr hconst, Measure.map_const, measure_univ, one_smul]

end MathlibExt.Probability.Statistics
