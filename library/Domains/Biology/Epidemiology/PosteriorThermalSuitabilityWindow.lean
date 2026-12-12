/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.TemperatureDependentReproductionNumber
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Posterior thermal suitability window

A Bayesian fit of the thermal responses of the traits entering a temperature-dependent
reproduction number `R₀(T)` induces a posterior distribution over the curve `T ↦ R₀(T)`.
This module models that posterior as a measure `P` on a space `Ω` of draws, with
`R T ω` the value at temperature `T` of the curve of draw `ω`.

## Main definitions

* `posteriorPositiveProb P R T`: the posterior probability `P {ω | 0 < R T ω}` that
  `R₀(T) > 0`.
* `suitabilitySet P R α`: the suitability set `{T | α ≤ posteriorPositiveProb P R T}`.
* `exposure S monthlyMean`: the number of months `m : Fin 12` whose mean temperature
  `monthlyMean m` lies in `S`.

## Main results

* `suitabilitySet_antitone`: the sets are nested, `𝒯_{α'} ⊆ 𝒯_α` for `α ≤ α'`.
* `ordConnected_suitabilitySet_of_unimodal`, `ordConnected_suitabilitySet`: if the posterior
  probability curve is unimodal (respectively quasi-concave), every suitability set is an
  interval (`Set.OrdConnected`).
* `suitabilitySet_eq_Icc`: with upper semicontinuity, nonemptiness and boundedness added,
  the set is the closed interval `[inf, sup]`.
* `exposure_le_twelve`, `exposure_mono`, `exposure_suitabilitySet_antitone`: exposure is
  an integer in `{0, …, 12}` and does not decrease when the suitability set grows.

Unimodality of each posterior draw does not imply an interval: see the counterexample in the
tests (two equally weighted draws, each positive exactly on one of two disjoint intervals).

## References

* Ryan SJ, Carlson CJ, Mordecai EA, Johnson LR, "Global expansion and redistribution of
  Aedes-borne virus transmission risk with climate change", PLOS Neglected Tropical
  Diseases 13:e0007213 (2019), "The temperature dependent R₀ model",
  https://doi.org/10.1371/journal.pntd.0007213.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.PosteriorThermalSuitabilityWindow

open MeasureTheory Set

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The posterior probability that the reproduction number at temperature `T` is positive:
`P.real {ω | 0 < R T ω}`, where `P` is the posterior measure on draws `ω` and `R T ω` is the
value at `T` of the curve `R₀(·)` of draw `ω`. It is a probability when `P` is a probability
measure. The definition takes any measure `P`: the value is then the mass of the event as a
real number, with an infinite mass read as `0`. No measurability of the event is assumed, so
for a non-measurable event this is the value of the outer measure.

Source: Ryan, Carlson, Mordecai, Johnson, PLOS Negl. Trop. Dis. 13 (2019) e0007213, Methods,
"The temperature dependent R0 Model", the paragraph beginning "Once we obtained our posterior
samples" (`Prob(R0 > 0)` at each temperature),
https://doi.org/10.1371/journal.pntd.0007213. -/
noncomputable def posteriorPositiveProb (P : Measure Ω) (R : ℝ → Ω → ℝ) (T : ℝ) : ℝ :=
  P.real {ω | 0 < R T ω}

/-- The suitability set `𝒯_α = {T | Pr(R₀(T) > 0 | data) ≥ α}` of temperatures at which the
posterior probability `posteriorPositiveProb P R T` of nonzero transmission potential is at
least `α`. The definition is made for every real `α` and every measure `P`; the source uses
the level `α = 0.975`. For levels outside `(0, 1]` see `suitabilitySet_eq_univ_of_nonpos`
and `suitabilitySet_eq_empty_of_one_lt`.

Source: Ryan, Carlson, Mordecai, Johnson, PLOS Negl. Trop. Dis. 13 (2019) e0007213, Methods,
"The temperature dependent R0 Model", the paragraph beginning "Once we obtained our posterior
samples" (the cutoff `Prob(R0 > 0) = α`, with `α = 0.975`), and Fig 2 caption
("greater or equal to 97.5%"), https://doi.org/10.1371/journal.pntd.0007213. -/
def suitabilitySet (P : Measure Ω) (R : ℝ → Ω → ℝ) (α : ℝ) : Set ℝ :=
  {T | α ≤ posteriorPositiveProb P R T}

open WantedExt.Biology.TemperatureDependentReproductionNumberWanted
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

/-- Posterior draws of the traits give posterior draws of `R₀` through the Ross–Macdonald
model `infectionMatrix`, `removalMatrix`. At a temperature `T` at which every draw satisfies
the hypotheses of `R0_temperature_formula` (`N, r > 0`, `μ, PDR > 0`, `a, b, c, EFD, MDR ≥ 0`
and `pEA ∈ [0, 1]`), the posterior probability that `R₀(T) > 0` is the posterior probability
that `a, b, c, EFD, pEA, MDR` are all positive at `T`. The hypotheses `PDR > 0` and `pEA ≤ 1`
are those of `R0_temperature_formula`, which the proof applies.

Source: derived here from `R0_temperature_formula`. -/
theorem posteriorPositiveProb_traits (P : Measure Ω)
    (a b c μ PDR EFD pEA MDR : Ω → ℝ → ℝ) (N r : ℝ) (hN : 0 < N) (hr : 0 < r) (T : ℝ)
    (ha : ∀ ω, 0 ≤ a ω T) (hb : ∀ ω, 0 ≤ b ω T) (hc : ∀ ω, 0 ≤ c ω T)
    (hμ : ∀ ω, 0 < μ ω T) (hPDR : ∀ ω, 0 < PDR ω T) (hEFD : ∀ ω, 0 ≤ EFD ω T)
    (hpEA : ∀ ω, pEA ω T ∈ Icc (0 : ℝ) 1) (hMDR : ∀ ω, 0 ≤ MDR ω T) :
    posteriorPositiveProb P
      (fun T ω => R0 (infectionMatrix (a ω T) (b ω T) (c ω T) (μ ω T) (PDR ω T)
        (EFD ω T) (pEA ω T) (MDR ω T) N) (removalMatrix r (μ ω T))) T
      = P.real {ω | 0 < a ω T ∧ 0 < b ω T ∧ 0 < c ω T ∧ 0 < EFD ω T ∧
          0 < pEA ω T ∧ 0 < MDR ω T} := by
  unfold posteriorPositiveProb
  congr 1
  ext ω
  have h := (R0_temperature_formula {T} (a ω) (b ω) (c ω) (μ ω) (PDR ω) (EFD ω) (pEA ω)
    (MDR ω) N r hN hr (fun _ hT => hT ▸ ha ω) (fun _ hT => hT ▸ hb ω)
    (fun _ hT => hT ▸ hc ω) (fun _ hT => hT ▸ hμ ω) (fun _ hT => hT ▸ hPDR ω)
    (fun _ hT => hT ▸ hEFD ω) (fun _ hT => hT ▸ hpEA ω) (fun _ hT => hT ▸ hMDR ω)).2.2.2 T rfl
  exact h

/-- For every measure `P`, the level `α ≤ 0` is reached at every temperature: the suitability
set is all of `ℝ`.

Source: derived here. -/
theorem suitabilitySet_eq_univ_of_nonpos (P : Measure Ω) (R : ℝ → Ω → ℝ) {α : ℝ}
    (hα : α ≤ 0) : suitabilitySet P R α = univ := by
  refine Set.eq_univ_iff_forall.mpr fun T => ?_
  exact le_trans hα measureReal_nonneg

/-- For a probability measure `P`, the level `α > 1` is reached at no temperature: the
suitability set is empty.

Source: derived here. -/
theorem suitabilitySet_eq_empty_of_one_lt (P : Measure Ω) [IsProbabilityMeasure P]
    (R : ℝ → Ω → ℝ) {α : ℝ} (hα : 1 < α) : suitabilitySet P R α = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun T hT => ?_
  have h : α ≤ 1 := le_trans hT measureReal_le_one
  exact absurd hα (not_lt.mpr h)

/-- For a probability measure, the posterior probability of positivity lies in `[0, 1]`.

Source: derived here. -/
theorem posteriorPositiveProb_mem_Icc (P : Measure Ω) [IsProbabilityMeasure P]
    (R : ℝ → Ω → ℝ) (T : ℝ) : posteriorPositiveProb P R T ∈ Icc (0 : ℝ) 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

/-- The suitability sets are nested: `𝒯_{α'} ⊆ 𝒯_α` whenever `α ≤ α'`.

Source: derived here. -/
theorem suitabilitySet_antitone (P : Measure Ω) (R : ℝ → Ω → ℝ) {α α' : ℝ}
    (h : α ≤ α') : suitabilitySet P R α' ⊆ suitabilitySet P R α :=
  fun _ hT => h.trans hT

/-- If the posterior probability curve `T ↦ Pr(R₀(T) > 0)` is quasi-concave, every
suitability set is an interval (a `Set.OrdConnected` subset of `ℝ`, possibly empty, open or
unbounded).

Source: derived here. -/
theorem ordConnected_suitabilitySet (P : Measure Ω) (R : ℝ → Ω → ℝ)
    (hq : QuasiconcaveOn ℝ univ (posteriorPositiveProb P R)) (α : ℝ) :
    (suitabilitySet P R α).OrdConnected := by
  have h : Convex ℝ (suitabilitySet P R α) := by
    have := hq α
    simpa [suitabilitySet] using this
  exact h.ordConnected

/-- If the posterior probability curve is unimodal with mode `m` (nondecreasing up to `m`,
nonincreasing from `m`), every suitability set is an interval (`Set.OrdConnected`, possibly
empty, open or unbounded).

Source: derived here. -/
theorem ordConnected_suitabilitySet_of_unimodal (P : Measure Ω) (R : ℝ → Ω → ℝ) (m : ℝ)
    (hmono : MonotoneOn (posteriorPositiveProb P R) (Iic m))
    (hanti : AntitoneOn (posteriorPositiveProb P R) (Ici m)) (α : ℝ) :
    (suitabilitySet P R α).OrdConnected := by
  refine ⟨fun x hx y hy z hz => ?_⟩
  by_cases hzm : z ≤ m
  · exact hx.trans (hmono (mem_Iic.mpr (hz.1.trans hzm)) (mem_Iic.mpr hzm) hz.1)
  · have hmz : m ≤ z := le_of_not_ge hzm
    exact hy.trans (hanti (mem_Ici.mpr hmz) (mem_Ici.mpr (hmz.trans hz.2)) hz.2)

/-- With a quasi-concave and upper semicontinuous posterior probability curve, a nonempty
suitability set that is bounded below and above is the closed interval
`[T_min(α), T_max(α)] = [sInf, sSup]` of its endpoints.

Source: derived here. -/
theorem suitabilitySet_eq_Icc (P : Measure Ω) (R : ℝ → Ω → ℝ)
    (hq : QuasiconcaveOn ℝ univ (posteriorPositiveProb P R))
    (husc : UpperSemicontinuous (posteriorPositiveProb P R)) (α : ℝ)
    (hne : (suitabilitySet P R α).Nonempty) (hlo : BddBelow (suitabilitySet P R α))
    (hhi : BddAbove (suitabilitySet P R α)) :
    suitabilitySet P R α = Icc (sInf (suitabilitySet P R α)) (sSup (suitabilitySet P R α)) :=
  eq_Icc_csInf_csSup_of_connected_bdd_closed
    ⟨hne, (ordConnected_suitabilitySet P R hq α).isPreconnected⟩ hlo hhi
    (husc.isClosed_preimage α)

open Classical in
/-- The exposure of a location: the number of months `m : Fin 12` whose mean temperature
`monthlyMean m` lies in the suitability set `S`.

Source: Ryan, Carlson, Mordecai, Johnson, PLOS Negl. Trop. Dis. 13 (2019) e0007213, Methods,
"Current and future climates" (mean monthly temperatures), Fig 1 caption ("months of
exposure") and Results, first paragraph, https://doi.org/10.1371/journal.pntd.0007213. -/
noncomputable def exposure (S : Set ℝ) (monthlyMean : Fin 12 → ℝ) : ℕ :=
  (Finset.univ.filter fun m => monthlyMean m ∈ S).card

/-- The exposure is an integer in `{0, 1, …, 12}`.

Source: derived here. -/
theorem exposure_le_twelve (S : Set ℝ) (monthlyMean : Fin 12 → ℝ) :
    exposure S monthlyMean ≤ 12 := by
  classical
  unfold exposure
  calc _ ≤ (Finset.univ : Finset (Fin 12)).card := Finset.card_filter_le _ _
    _ = 12 := by simp

/-- Enlarging the set of suitable temperatures does not decrease the exposure.

Source: derived here. -/
theorem exposure_mono {S S' : Set ℝ} (h : S ⊆ S') (monthlyMean : Fin 12 → ℝ) :
    exposure S monthlyMean ≤ exposure S' monthlyMean := by
  classical
  unfold exposure
  exact Finset.card_le_card (fun m hm => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    exact h hm)

/-- A higher posterior probability level `α'` gives an exposure no larger than level `α ≤ α'`.

Source: derived here. -/
theorem exposure_suitabilitySet_antitone (P : Measure Ω) (R : ℝ → Ω → ℝ) {α α' : ℝ}
    (h : α ≤ α') (monthlyMean : Fin 12 → ℝ) :
    exposure (suitabilitySet P R α') monthlyMean ≤ exposure (suitabilitySet P R α) monthlyMean :=
  exposure_mono (suitabilitySet_antitone P R h) monthlyMean

end Domains.Biology.Epidemiology.PosteriorThermalSuitabilityWindow
