/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Neuroscience.WordSurprisal
public import Mathlib.Data.List.Infix
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! # Surprisal under structural ambiguity -/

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
public theorem_wanted structuralAmbiguitySurprisal_spec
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

end WantedExt.Biology.StructuralAmbiguitySurprisalWanted
