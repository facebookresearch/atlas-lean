/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Neuroscience.WordSurprisal
public import Mathlib.Data.List.Infix
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Surprisal under structural ambiguity

`WantedExt.Biology.StructuralAmbiguitySurprisalWanted.structuralPrefixProbability`,
`WantedExt.Biology.StructuralAmbiguitySurprisalWanted.analysisWeight`, and
`WantedExt.Biology.StructuralAmbiguitySurprisalWanted.analysisContinuation` describe
prefix mass and the conditional predictions of structural analyses.
`WantedExt.Biology.StructuralAmbiguitySurprisalWanted.surprisal_change_base` converts
bit-based surprisal to a logarithm base greater than one.

## Main results

`WantedExt.Biology.StructuralAmbiguitySurprisalWanted.structuralAmbiguitySurprisal_spec`
relates the induced sentence distribution to structural prefix probabilities, proves the
mixture over a countable partition of positive-mass analyses, and gives the Bayes update.
The prefix has positive probability and the logarithm base is greater than one.

Sources: John Hale, "A Probabilistic Earley Parser as a Psycholinguistic Model" (2001),
Sections 1, 3, 4 and 6.1, https://doi.org/10.3115/1073336.1073357;
Roger Levy, "Expectation-based syntactic comprehension" (2008), Section 2.1,
https://doi.org/10.1016/j.cognition.2007.05.006;
John Hale, "Information-theoretical complexity metrics" (2016), Sections 4.2 and 5.1,
https://doi.org/10.1111/lnc3.12196.
-/

@[expose] public section

namespace WantedExt.Biology.StructuralAmbiguitySurprisalWanted

open scoped ENNReal Topology
open WantedExt.Biology.WordSurprisalWanted

/-- The prefix probability of a word string `u` under a distribution `P` on complete
structures with yield `y`: the total probability of the structures whose yield begins
with `u`. Sentences are lists with an implicit final end symbol. -/
noncomputable def structuralPrefixProbability {V T : Type*} (P : PMF T) (y : T → List V)
    (u : List V) : ℝ≥0∞ :=
  P.toOuterMeasure {t | u <+: y t}

/-- The mass of `A j` divided by the prefix probability of `u`. When that prefix probability is
positive and every structure in `A j` has a yield beginning with `u`, this ratio is the conditional
probability of `A j` given `u`. -/
noncomputable def analysisWeight {V T J : Type*} (P : PMF T) (y : T → List V)
    (u : List V) (A : J → Set T) (j : J) : ℝ≥0∞ :=
  P.toOuterMeasure (A j) / structuralPrefixProbability P y u

/-- The probability that analysis `j` continues with the word `w`: the mass of the
structures in `A j` whose yield begins with `u ++ [w]`, divided by the mass of `A j`. -/
noncomputable def analysisContinuation {V T J : Type*} (P : PMF T) (y : T → List V)
    (u : List V) (w : V) (A : J → Set T) (j : J) : ℝ≥0∞ :=
  P.toOuterMeasure (A j ∩ {t | (u ++ [w]) <+: y t}) / P.toOuterMeasure (A j)

private theorem surprisal_change_base (q : ℝ≥0∞) (b : ℝ) (hb : 1 < b) :
    InformationTheory.surprisal q / ENNReal.ofReal (Real.logb 2 b) =
      if q = 0 then ∞ else ENNReal.ofReal (-Real.logb b q.toReal) := by
  have hlog : 0 < Real.logb 2 b := Real.logb_pos one_lt_two hb
  by_cases hq : q = 0
  · simp [hq, InformationTheory.surprisal_zero,
      ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
  · rw [ite_eq_right hq, InformationTheory.surprisal_of_ne_zero hq,
      ← ENNReal.ofReal_div_of_pos hlog]
    congr 1
    simp only [Real.logb, neg_div]
    rw [div_div_div_cancel_right₀ (Real.log_pos one_lt_two).ne']

/-- **Surprisal under structural ambiguity.** Let `P` be a distribution on a countable set of
complete structures with yield `y`, and let `u` be a prefix of positive prefix probability.
The sentence distribution induced by `y` then predicts the next word `w` after `u` with
probability `α(uw)/α(u)`, the ratio of the structural prefix probabilities, and its surprisal
in base `b > 1` is `log_b α(u) - log_b α(uw)`. When the structures beginning with `u` are
partitioned into countably many analyses of positive mass, the conditional probability is the
mixture `∑ π_j q_j(w)` of the per-analysis predictions, its surprisal is `-log_b` of that
mixture, and after a positive-probability continuation each analysis updates by Bayes' rule.
The structural prefix probabilities agree with the prefix probabilities of the induced
sentence distribution. Sentences are lists with an implicit final end symbol, as in
`WordSurprisalWanted`; the next word is `some w`, and `-log_b 0` is `∞`.

Sources: John Hale, "A Probabilistic Earley Parser as a Psycholinguistic Model" (2001),
Sections 1, 3, 4 and 6.1, https://doi.org/10.3115/1073336.1073357;
Roger Levy, "Expectation-based syntactic comprehension" (2008), Section 2.1,
https://doi.org/10.1016/j.cognition.2007.05.006;
John Hale, "Information-theoretical complexity metrics" (2016), Sections 4.2 and 5.1,
https://doi.org/10.1111/lnc3.12196. -/
public theorem structuralAmbiguitySurprisal_spec
    {V T J : Type*} [Countable T] [Countable J]
    (P : PMF T) (y : T → List V) (u : List V)
    (hu : 0 < structuralPrefixProbability P y u)
    (b : ℝ) (hb : 1 < b) (w : V)
    (A : J → Set T)
    (hdisj : Pairwise fun j k => Disjoint (A j) (A k))
    (hcover : ⋃ j, A j = {t | u <+: y t})
    (hpos : ∀ j, 0 < P.toOuterMeasure (A j)) :
    prefixProbability (P.map y) u = structuralPrefixProbability P y u ∧
    prefixProbability (P.map y) (u ++ [w]) =
      structuralPrefixProbability P y (u ++ [w]) ∧
    nextSymbolProbability (P.map y) u (some w) =
      structuralPrefixProbability P y (u ++ [w]) / structuralPrefixProbability P y u ∧
    wordSurprisal (P.map y) b u (some w) =
      (if structuralPrefixProbability P y (u ++ [w]) = 0 then ∞
       else ENNReal.ofReal (Real.logb b (structuralPrefixProbability P y u).toReal -
        Real.logb b (structuralPrefixProbability P y (u ++ [w])).toReal)) ∧
    nextSymbolProbability (P.map y) u (some w) =
      ∑' j, analysisWeight P y u A j * analysisContinuation P y u w A j ∧
    wordSurprisal (P.map y) b u (some w) =
      (if (∑' j, analysisWeight P y u A j * analysisContinuation P y u w A j) = 0 then ∞
       else ENNReal.ofReal (-Real.logb b
        (∑' j, analysisWeight P y u A j * analysisContinuation P y u w A j).toReal)) ∧
    (nextSymbolProbability (P.map y) u (some w) ≠ 0 →
      ∀ j, P.toOuterMeasure (A j ∩ {t | (u ++ [w]) <+: y t}) /
        structuralPrefixProbability P y (u ++ [w]) =
        analysisWeight P y u A j * analysisContinuation P y u w A j /
          (∑' l, analysisWeight P y u A l * analysisContinuation P y u w A l))
    := by
  have hprefix (v : List V) :
      prefixProbability (P.map y) v = structuralPrefixProbability P y v :=
    PMF.toOuterMeasure_map_apply y P {s | v <+: s}
  have hfinite (s : Set T) : P.toOuterMeasure s ≠ ∞ := by
    rw [PMF.toOuterMeasure_apply]
    exact P.tsum_coe_indicator_ne_top s
  have hu0 : structuralPrefixProbability P y u ≠ 0 := ne_of_gt hu
  have hut : structuralPrefixProbability P y u ≠ ∞ := hfinite _
  have hsub : {t | (u ++ [w]) <+: y t} ⊆ {t | u <+: y t} :=
    fun _ ht => (List.prefix_append u [w]).trans ht
  have hnext : nextSymbolProbability (P.map y) u (some w) =
      structuralPrefixProbability P y (u ++ [w]) / structuralPrefixProbability P y u := by
    simp only [nextSymbolProbability, nextSymbolMass, hprefix]
  have hterm (j : J) : analysisWeight P y u A j * analysisContinuation P y u w A j =
      P.toOuterMeasure (A j ∩ {t | (u ++ [w]) <+: y t}) /
        structuralPrefixProbability P y u := by
    rw [analysisWeight, analysisContinuation, mul_comm]
    exact ENNReal.div_mul_div_cancel (ne_of_gt (hpos j)) (hfinite _)
  have hpartition : (⋃ j, A j ∩ {t | (u ++ [w]) <+: y t}) =
      {t | (u ++ [w]) <+: y t} := by
    rw [← Set.iUnion_inter, hcover]
    exact Set.inter_eq_right.mpr hsub
  have hadd : structuralPrefixProbability P y (u ++ [w]) =
      ∑' j, P.toOuterMeasure (A j ∩ {t | (u ++ [w]) <+: y t}) := by
    let : MeasurableSpace T := ⊤
    have hd : Pairwise fun j k => Disjoint
        (A j ∩ {t | (u ++ [w]) <+: y t}) (A k ∩ {t | (u ++ [w]) <+: y t}) :=
      fun _ _ hjk => (hdisj hjk).mono Set.inter_subset_left Set.inter_subset_left
    have hm := MeasureTheory.measure_iUnion (μ := P.toMeasure) hd
      (fun _ => MeasurableSet.of_discrete)
    simpa only [structuralPrefixProbability, hpartition,
      PMF.toMeasure_apply_eq_toOuterMeasure_apply P MeasurableSet.of_discrete] using hm
  have hmix : nextSymbolProbability (P.map y) u (some w) =
      ∑' j, analysisWeight P y u A j * analysisContinuation P y u w A j := by
    simp only [hterm, div_eq_mul_inv, ENNReal.tsum_mul_right, hnext, hadd]
  have hs : wordSurprisal (P.map y) b u (some w) =
      if nextSymbolProbability (P.map y) u (some w) = 0 then ∞
      else ENNReal.ofReal (-Real.logb b (nextSymbolProbability (P.map y) u (some w)).toReal) :=
    surprisal_change_base _ b hb
  have hzero : nextSymbolProbability (P.map y) u (some w) = 0 ↔
      structuralPrefixProbability P y (u ++ [w]) = 0 := by
    rw [hnext, ENNReal.div_eq_zero_iff, or_iff_left hut]
  have hsurp : wordSurprisal (P.map y) b u (some w) =
      if structuralPrefixProbability P y (u ++ [w]) = 0 then ∞
      else ENNReal.ofReal (Real.logb b (structuralPrefixProbability P y u).toReal -
        Real.logb b (structuralPrefixProbability P y (u ++ [w])).toReal) := by
    rw [hs]
    by_cases hw0 : structuralPrefixProbability P y (u ++ [w]) = 0
    · rw [ite_eq_left hw0, ite_eq_left (hzero.mpr hw0)]
    · rw [ite_eq_right hw0, ite_eq_right (fun h => hw0 (hzero.mp h)), hnext,
        ENNReal.toReal_div, Real.logb_div
          (ENNReal.toReal_ne_zero.mpr ⟨hw0, hfinite _⟩)
          (ENNReal.toReal_ne_zero.mpr ⟨hu0, hut⟩), neg_sub]
  refine ⟨hprefix u, hprefix (u ++ [w]), hnext, hsurp, hmix, ?_, ?_⟩
  · simpa only [hmix] using hs
  · intro _ j
    rw [hterm, ← hmix, hnext]
    symm
    rw [div_eq_mul_inv, ENNReal.inv_div (Or.inl hut) (Or.inl hu0)]
    exact ENNReal.div_mul_div_cancel hu0 hut

end WantedExt.Biology.StructuralAmbiguitySurprisalWanted
