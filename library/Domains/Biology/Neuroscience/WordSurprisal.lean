/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.FiniteEntropy
public import Mathlib.Data.List.Infix

/-! # Surprisal of a word in its context

The prefix probability of a word string under a distribution on finite sentences, the mass of
each possible next symbol, the next-symbol probability, and the surprisal of the next symbol in
a given base.

## Main results

* `WantedExt.Biology.WordSurprisalWanted.wordSurprisal_spec`: the basic properties of the prefix
  probability, the next-symbol probability and the surprisal. -/

@[expose] public section

namespace WantedExt.Biology.WordSurprisalWanted

open scoped ENNReal

/-- The prefix probability of a word string `u` under a distribution `P` on finite sentences: the
total probability of the sentences that begin with `u`, `u` itself included. A list represents a
sentence with its final end symbol implicit. -/
noncomputable def prefixProbability {V : Type*} (P : PMF (List V)) (u : List V) : ℝ≥0∞ :=
  P.toOuterMeasure {y | u <+: y}

/-- The mass of each possible next symbol after the prefix `u`: for the end symbol (`none`), the
probability `P u` of the completed sentence `u`; for a word `w` (`some w`), the prefix probability
of `u` followed by `w`. -/
noncomputable def nextSymbolMass {V : Type*} (P : PMF (List V)) (u : List V) :
    Option V → ℝ≥0∞
  | none => P u
  | some w => prefixProbability P (u ++ [w])

noncomputable def nextSymbolProbability {V : Type*} (P : PMF (List V)) (u : List V)
    (w : Option V) : ℝ≥0∞ :=
  nextSymbolMass P u w / prefixProbability P u

/-- The surprisal in base `b` of the next symbol `w` after the prefix `u`: the surprisal in bits of
the next-symbol probability `P(w | u)`, the mass of `w` after `u` divided by the prefix probability
of `u`, divided by `log₂ b`. Intended for `1 < b`. -/
noncomputable def wordSurprisal {V : Type*} (P : PMF (List V)) (b : ℝ) (u : List V)
    (w : Option V) : ℝ≥0∞ :=
  InformationTheory.surprisal (nextSymbolProbability P u w) /
    ENNReal.ofReal (Real.logb 2 b)

/-- For a probability distribution on finite sentences over a countable vocabulary, the empty
prefix has probability one. After a positive-probability prefix, the next-symbol probability is
its extension mass divided by the prefix mass, with termination using the completed sentence's
mass. Surprisal in any real base `b > 1` is the extended nonnegative value `-log_b P(w | u)`,
with infinity at probability zero. At base two it is `InformationTheory.surprisal`, in bits.
Sentences are lists with an implicit final end symbol, including the empty list; next symbols
are `Option V`, whose `none` constructor is distinct from every vocabulary symbol `some w`.

Sources: John Hale, "A Probabilistic Earley Parser as a Psycholinguistic Model" (2001),
Sections 1 and 4, https://doi.org/10.3115/1073336.1073357;
Roger Levy, "Expectation-based syntactic comprehension" (2008), Section 2, Equation (2),
https://doi.org/10.1016/j.cognition.2007.05.006;
John Hale, "Information-theoretical complexity metrics" (2016), Sections 4.2 and 5.1,
https://doi.org/10.1111/lnc3.12196. -/
@[nolint unusedArguments] -- `[Countable V]` keeps the `Wanted` entry's statement
public theorem wordSurprisal_spec {V : Type*} [Countable V] (P : PMF (List V))
    (b : ℝ) (hb : 1 < b) (u : List V) (hu : 0 < prefixProbability P u) (w : Option V) :
    prefixProbability P [] = 1 ∧
    nextSymbolProbability P u w ≤ 1 ∧
    (nextSymbolProbability P u w ≠ 0 →
      0 ≤ -Real.logb b (nextSymbolProbability P u w).toReal) ∧
    wordSurprisal P b u w =
      (if nextSymbolProbability P u w = 0 then ∞
       else ENNReal.ofReal (-Real.logb b (nextSymbolProbability P u w).toReal)) ∧
    wordSurprisal P 2 u w = InformationTheory.surprisal (nextSymbolProbability P u w) := by
  -- The prefix mass of `u` bounds the mass of every next symbol.
  have hmass : nextSymbolMass P u w ≤ prefixProbability P u := by
    cases w with
    | none =>
      rw [nextSymbolMass, prefixProbability, ← PMF.toOuterMeasure_apply_singleton]
      exact MeasureTheory.measure_mono (Set.singleton_subset_iff.2 (List.prefix_refl u))
    | some w => exact MeasureTheory.measure_mono fun y hy => (List.prefix_append u [w]).trans hy
  have hfin : prefixProbability P u ≠ ∞ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc prefixProbability P u ≤ P.toOuterMeasure Set.univ :=
          MeasureTheory.measure_mono (Set.subset_univ _)
      _ = 1 := (PMF.toOuterMeasure_apply_eq_one_iff P _).2 (Set.subset_univ _)
  have hle : nextSymbolProbability P u w ≤ 1 :=
    (ENNReal.div_le_iff hu.ne' hfin).2 (by rwa [one_mul])
  have hlog : 0 < Real.logb 2 b := Real.logb_pos one_lt_two hb
  refine ⟨(PMF.toOuterMeasure_apply_eq_one_iff P _).2 fun y _ => List.nil_prefix, hle,
    fun _ => ?_, ?_, ?_⟩
  · exact neg_nonneg.2 (Real.logb_nonpos hb ENNReal.toReal_nonneg
      (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle))
  · rw [wordSurprisal, InformationTheory.surprisal]
    split_ifs with h
    · exact ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top
    · rw [← ENNReal.ofReal_div_of_pos hlog]
      congr 1
      have h2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      have hb' : Real.log b ≠ 0 := (Real.log_pos hb).ne'
      simp only [Real.logb]
      field_simp
  · rw [wordSurprisal, Real.logb_self_eq_one one_lt_two, ENNReal.ofReal_one, div_one]

end WantedExt.Biology.WordSurprisalWanted
