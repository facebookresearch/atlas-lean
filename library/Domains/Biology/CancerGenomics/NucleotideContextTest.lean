/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Clustering.BayesianHierarchy
public import Domains.Biology.CancerGenomics.NucleotideContextPValue
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Nucleotide-context tests with a lower bound on the simulated count

`nucleotideContextTest` groups samples by the posterior probability of a common mutational
process. The cohort likelihood, prior on process partitions, stopping rule and background
fit are parameters. The choice of posterior linkage is a convention here.

Filtering the regional count law before placing mutations conditions the joint null law.
It rescales all retained masses by the same factor, so the strict comparison can still use
the original null law. The fraction among retained trials estimates a conditional probability.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open Domains.Biology.CancerGenomics.NucleotideContext
open Domains.Biology.CancerGenomics.NucleotideContextPValue

namespace Domains.Biology.CancerGenomics.NucleotideContextTest

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private lemma filtered_mass (q : PMF ℕ) (m : Mutability ι) {n : ℕ}
    (h : ∃ k ∈ Set.Ici n, k ∈ q.support) (v : ι → ℕ) (hv : n ≤ ∑ i, v i) :
    nullLaw (q.filter (Set.Ici n) h) m v =
      nullLaw q m v * (q.toOuterMeasure (Set.Ici n))⁻¹ := by
  rw [nullLaw_apply, nullLaw_apply, PMF.filter_apply, Set.indicator_of_mem (Set.mem_Ici.2 hv),
    PMF.toOuterMeasure_apply, mul_right_comm]

/-- **Conditioning before placement.** For a gene with positive mutabilities on a nonempty
finite set of candidates, suppose the regional count has positive probability of reaching `n`.
Filtering that count to `k ≥ n` before multinomial placement gives exactly the joint null law
conditioned on at least `n` mutations. -/
public theorem nullLaw_filter (q : PMF ℕ) (m : Mutability ι) {n : ℕ}
    (h : ∃ k ∈ Set.Ici n, k ∈ q.support) :
    (nullLaw (q.filter (Set.Ici n) h) m).toMeasure =
      (nullLaw q m).toMeasure[|{v | n ≤ ∑ i, v i}] := by
  let A : Set (ι → ℕ) := {v | n ≤ ∑ i, v i}
  have ht : (nullLaw q m).toMeasure A = q.toOuterMeasure (Set.Ici n) := by
    rw [PMF.toMeasure_apply_eq_toOuterMeasure]
    change (nullLaw q m).toOuterMeasure ((fun v => ∑ i, v i) ⁻¹' Set.Ici n) = _
    rw [← PMF.toOuterMeasure_map_apply, map_sum_nullLaw]
  apply Measure.ext_of_singleton
  intro v
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton v),
    cond_apply A.to_countable.measurableSet, ht]
  by_cases hv : v ∈ A
  · rw [Set.inter_singleton_of_mem hv, PMF.toMeasure_apply_singleton _ _
      (measurableSet_singleton v), filtered_mass q m h v hv, mul_comm]
  · rw [Set.inter_singleton_of_notMem hv, measure_empty, mul_zero, nullLaw_apply,
      PMF.filter_apply_eq_zero_of_notMem h hv, zero_mul]

/-- **Strict rankings after truncation.** Given a regional law with positive mass above or
at the observed total, filtering the count to that tail leaves the set of extreme scenarios
unchanged. Scenarios tied with the observation still do not count. -/
public theorem extremeSet_filter (q : PMF ℕ) (m : Mutability ι) (v₀ : ι → ℕ)
    (h : ∃ k ∈ Set.Ici (∑ i, v₀ i), k ∈ q.support) :
    extremeSet (q.filter _ h) m v₀ = extremeSet q m v₀ := by
  have h₀ : q.toOuterMeasure (Set.Ici (∑ i, v₀ i)) ≠ 0 := by
    rw [Ne, PMF.toOuterMeasure_apply_eq_zero_iff, disjoint_comm, Set.not_disjoint_iff]
    exact h
  have htop : q.toOuterMeasure (Set.Ici (∑ i, v₀ i)) ≠ ∞ := by
    rw [PMF.toOuterMeasure_apply]
    exact q.tsum_coe_indicator_ne_top _
  ext v
  simp only [extremeSet, Set.mem_ofPred_eq]
  refine and_congr_right fun hv => ?_
  rw [filtered_mass q m h v hv, filtered_mass q m h v₀ le_rfl,
    ENNReal.mul_lt_mul_iff_left (ENNReal.inv_ne_zero.2 htop) (ENNReal.inv_ne_top.2 h₀)]

/-- **Limit for tail-conditioned simulations.** Let `q` be the regional law, `m` positive
candidate mutabilities and `v₀` the observed counts. If the regional upper tail starting at
the observed total has positive mass, draw independent scenarios using the filtered regional
law. Almost surely every draw reaches the observed total, and the fraction with strictly lower
original joint probability tends to the conditional probability of that comparison. Multiplying
the fraction by the regional tail mass instead gives a consistent estimate of `contextPValue`. -/
public theorem tendsto_conditional_scenarioFraction (q : PMF ℕ) (m : Mutability ι) (v₀ : ι → ℕ)
    (h : ∃ k ∈ Set.Ici (∑ i, v₀ i), k ∈ q.support) :
    ∀ᵐ sims ∂Measure.infinitePi (fun _ : ℕ => (nullLaw (q.filter _ h) m).toMeasure),
      (∀ j, ∑ i, v₀ i ≤ ∑ i, sims j i) ∧
      Tendsto (scenarioFraction q m v₀ sims) atTop
        (𝓝 ((nullLaw q m).toMeasure[{v | nullLaw q m v < nullLaw q m v₀} |
          {v | ∑ i, v₀ i ≤ ∑ i, v i}]).toReal) ∧
      Tendsto (fun k => (q.toOuterMeasure (Set.Ici (∑ i, v₀ i))).toReal *
        scenarioFraction q m v₀ sims k) atTop (𝓝 (contextPValue q m v₀)) := by
  let r := q.filter _ h
  let A : Set (ι → ℕ) := {v | ∑ i, v₀ i ≤ ∑ i, v i}
  let B : Set (ι → ℕ) := {v | nullLaw q m v < nullLaw q m v₀}
  let μ := fun _ : ℕ => (nullLaw r m).toMeasure
  have ha : MeasurableSet A := A.to_countable.measurableSet
  have hall : ∀ᵐ sims ∂Measure.infinitePi μ, ∀ j, sims j ∈ A := by
    refine ae_all_iff.mpr fun j => (measurePreserving_eval_infinitePi μ j).quasiMeasurePreserving.ae
      (p := fun v => v ∈ A) ?_
    dsimp only [μ, r]
    rw [nullLaw_filter]
    exact ae_cond_mem ha
  have he : extremeSet r m v₀ = extremeSet q m v₀ := extremeSet_filter q m v₀ h
  have hf : scenarioFraction r m v₀ = scenarioFraction q m v₀ := by
    funext sims k
    simp only [scenarioFraction, he]
  have hp : contextPValue r m v₀ = ((nullLaw q m).toMeasure[B | A]).toReal := by
    rw [contextPValue, he, ← PMF.toMeasure_apply_eq_toOuterMeasure, nullLaw_filter]
    exact congrArg ENNReal.toReal (cond_inter_self ha B _)
  have hlim := tendsto_scenarioFraction r m v₀ (X := fun j (sims : ℕ → ι → ℕ) => sims j)
    (fun j => (measurePreserving_eval_infinitePi μ j).hasLaw)
    (fun _ _ hij => (iIndepFun_infinitePi (P := μ) (X := fun _ x => x)
      (fun _ => measurable_id)).indepFun hij)
  rw [hp, hf] at hlim
  filter_upwards [hall, hlim] with sims hs hl
  refine ⟨hs, hl, ?_⟩
  rw [contextPValue_eq_tail_mul_cond]
  exact hl.const_mul _

open Cslib.MachineLearning.Clustering.BayesianHierarchy Finset

/-- **Nucleotide-context test for a gene after Bayesian hierarchical grouping.** For the
finite cohort `s`, `model` gives prior weights on partitions by shared mutational process and
the likelihood of the observed profiles, with positive evidence. Merge a pair with largest
posterior probability of a common process until `stop` accepts the history or fewer than two
blocks remain. The test takes any such stopped history as input, including any resolution
of tied maxima. For the selected grouping the background fit supplies substitution counts
and counts by flanking offset and nucleotide. Only this fit must give each candidate a positive
product of its substitution factor and one factor per offset. `W` indexes the flanking offsets:
an extended window includes offsets beyond the two immediate neighbors, but shorter windows
are allowed too.

The `n` nonsynonymous positions are recorded with multiplicity. With the regional law at the
observed synonymous count, the joint null mass is the regional mass times the mutability-weighted
positional mass. The output gives the grouping, mutabilities, scenario law and simulated fraction.
Draws are conditioned on at least `n` mutations, an event of positive mass. The fraction counts
only draws of strictly lower original joint mass. Almost surely every draw meets the count bound,
the fraction converges to the conditional probability of a lower mass, and multiplying the
fraction by the regional tail mass gives a consistent estimate of the unconditional `contextPValue`.

Source: F. Dietlein et al., *Identification of cancer driver genes based on nucleotide context*,
Nature Genetics (2020), Results, Eq. (1) and context-dependent mutability (not read; unverified).
The posterior linkage, conditioning identity and convergence guarantee are specified here. -/
public noncomputable def nucleotideContextTest {S T W N : Type*} [DecidableEq S] [Fintype T]
    [Fintype W] {s : Finset S} (model : Model s) (stop : List (Finpartition s) → Prop)
    {past : List (Finpartition s)} {P : Finpartition s} (hP : History model stop past P)
    (hd : stop (P :: past) ∨ #P.parts < 2)
    (types : Finpartition s → T → ℕ) (flanks : Finpartition s → T → W → N → ℕ)
    (ref : T → N) (freq : N → W → N → ℝ) (kind : ι → T) (ctx : ι → W → N)
    (pos : History model stop past P → stop (P :: past) ∨ #P.parts < 2 →
      ∀ i, 0 < compositeLikelihood (types P) (flanks P) ref freq (kind i) (ctx i))
    (regional : ℕ → PMF ℕ) (synonymous : ℕ) {n : ℕ} (positions : Fin n → ι)
    (tail : ∃ k ∈ Set.Ici n, k ∈ (regional synonymous).support) :
    {out : Finpartition s × Mutability ι × PMF (ι → ℕ) × ((ℕ → ι → ℕ) → ℕ → ℝ) //
      let m := out.2.1
      let q := regional synonymous
      let obs := fun i => #{j | positions j = i}
      out.1 = P ∧
      (∀ i, m.score i = compositeLikelihood (types P) (flanks P) ref freq (kind i) (ctx i)) ∧
      nullLaw q m obs = q n * ENNReal.ofReal (positionalProb m n obs) ∧
      out.2.2.1.toMeasure = (nullLaw q m).toMeasure[|{v | n ≤ ∑ i, v i}] ∧
      out.2.2.2 = scenarioFraction q m obs ∧
      ∀ᵐ sims ∂Measure.infinitePi (fun _ : ℕ => out.2.2.1.toMeasure),
        (∀ j, n ≤ ∑ i, sims j i) ∧
        Tendsto (out.2.2.2 sims) atTop
          (𝓝 ((nullLaw q m).toMeasure[{v | nullLaw q m v < nullLaw q m obs} |
            {v | n ≤ ∑ i, v i}]).toReal) ∧
        Tendsto (fun k => (q.toOuterMeasure (Set.Ici n)).toReal * out.2.2.2 sims k)
          atTop (𝓝 (contextPValue q m obs))} := by
  let m : Mutability ι := ⟨_, pos hP hd⟩
  let q := regional synonymous
  let obs := fun i => #{j | positions j = i}
  have hn : ∑ i, obs i = n := by
    simpa [obs] using sum_card_fiberwise_eq_card_filter univ univ positions
  have h : ∃ k ∈ Set.Ici (∑ i, obs i), k ∈ q.support := hn.symm ▸ tail
  refine ⟨(P, m, nullLaw (q.filter _ h) m, scenarioFraction q m obs),
    rfl, fun _ => rfl, ?_, ?_, rfl, ?_⟩
  · change nullLaw q m obs = q n * ENNReal.ofReal (positionalProb m n obs)
    rw [nullLaw_apply, hn]
  · dsimp only
    rw [nullLaw_filter, hn]
  · filter_upwards [tendsto_conditional_scenarioFraction q m obs h] with sims hs
    simpa only [hn] using hs

end Domains.Biology.CancerGenomics.NucleotideContextTest
