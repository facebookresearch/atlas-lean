/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.NucleotideContextTest
import DomainsTest.Biology.CancerGenomics.NucleotideContextPValue
import Mathlib.Tactic.NormNum

/-! # Tests for regional truncation and the nucleotide-context test -/

open Finset ProbabilityTheory MeasureTheory
open Domains.Biology.CancerGenomics.NucleotideContext
open Domains.Biology.CancerGenomics.NucleotideContextPValue
open Domains.Biology.CancerGenomics.NucleotideContextTest
open DomainsTest.Biology.CancerGenomics.NucleotideContextPValue

namespace NucleotideContextTestExamples

private noncomputable def regional : PMF ℕ :=
  PMF.ofFinset (fun k => if k ∈ ({0, 2} : Finset ℕ) then 1 / 2 else 0) {0, 2}
    (by simp [ENNReal.inv_two_add_inv_two]) (fun _ h => ite_eq_right h)

private lemma tail : ∃ k ∈ Set.Ici 2, k ∈ regional.support :=
  ⟨2, Set.mem_Ici.mpr le_rfl, by simp [regional]⟩

private lemma half : regional.toOuterMeasure (Set.Ici 2) = 1 / 2 := by
  rw [PMF.toOuterMeasure_apply, tsum_eq_single 2]
  · simp [regional]
  · intro k hk
    by_cases h : 2 ≤ k
    · simp [Set.indicator_of_mem (Set.mem_Ici.mpr h), regional, hk, show k ≠ 0 by omega]
    · exact Set.indicator_of_notMem h _

private lemma retained : regional.filter _ tail = PMF.pure 2 := by
  ext k
  rw [PMF.filter_apply, ← PMF.toOuterMeasure_apply, half]
  by_cases hk : k = 2
  · subst k
    simp [regional]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  · rw [PMF.pure_apply_of_ne _ _ hk]
    by_cases h : 2 ≤ k
    · simp [Set.indicator_of_mem (Set.mem_Ici.mpr h), regional, hk, show k ≠ 0 by omega]
    · rw [Set.indicator_of_notMem h, zero_mul]

/-- Half of all trials survive the count cutoff. Among them only placement `(2,0)`
is less likely than `(1,1)`, so `1/16` conditionally gives `1/32` unconditionally. -/
example : contextPValue regional twoSite ![1, 1] = 1 / 32 := by
  let v : Fin 2 → ℕ := ![1, 1]
  have hn : ∑ i, v i = 2 := by simp [v, Fin.sum_univ_two]
  have hr : ∃ k ∈ Set.Ici (∑ i, v i), k ∈ regional.support := hn.symm ▸ tail
  have hE := extremeSet_filter regional twoSite v hr
  have hf : regional.filter _ hr = PMF.pure 2 := by simpa only [hn] using retained
  rw [hf] at hE
  have hA : MeasurableSet {x : Fin 2 → ℕ | ∑ i, v i ≤ ∑ i, x i} :=
    (Set.to_countable _).measurableSet
  have ht : regional.toOuterMeasure {n | ∑ i, v i ≤ n} = 1 / 2 := by rw [hn]; exact half
  change contextPValue regional twoSite v = _
  rw [contextPValue_eq_tail_mul_cond, ht, ← cond_inter_self hA,
    ← nullLaw_filter regional twoSite hr, hf]
  change (1 / 2 : ENNReal).toReal *
    ((nullLaw (PMF.pure 2) twoSite).toMeasure (extremeSet regional twoSite v)).toReal = _
  rw [← hE, PMF.toMeasure_apply_eq_toOuterMeasure]
  change (1 / 2 : ENNReal).toReal * contextPValue (PMF.pure 2) twoSite ![1, 1] = _
  rw [pValue_one_one]
  norm_num [ENNReal.toReal_div]

open Cslib.MachineLearning.Clustering.BayesianHierarchy in
/-- With one candidate and exactly one mutation, every simulated placement ties the
observation. No tie contributes to the reported fraction, regardless of the grouping. -/
example {S : Type*} [DecidableEq S] {s : Finset S} (model : Model s)
    (stop : List (Finpartition s) → Prop) {past P} (hP : History model stop past P)
    (hd : stop (P :: past) ∨ #P.parts < 2) (k : ℕ) :
    let test := nucleotideContextTest model stop hP hd (fun _ (_ : Unit) => 1)
      (fun _ _ (_ : Fin 4) (_ : Unit) => 1) (fun _ => ()) (fun _ _ _ => 1)
      (fun _ : Fin 1 => ()) (fun _ _ => ()) (fun _ _ _ =>
        compositeLikelihood_pos _ _ _ _ (by decide) (fun _ => by decide) (fun _ => zero_lt_one))
      PMF.pure 1 (fun _ : Fin 1 => (0 : Fin 1)) ⟨1, by simp, by simp⟩
    test.val.2.2.2 (fun _ _ => 1) k = 0 := by
  intro test
  rw [test.property.2.2.2.2.1]
  have he : (fun i : Fin 1 => #{_j : Fin 1 | (0 : Fin 1) = i}) = fun _ => 1 := by
    funext i
    simp [Subsingleton.elim i 0]
  generalize test.val.2.1 = m
  rw [he]
  simp [scenarioFraction, extremeSet]

open Cslib.MachineLearning.Clustering.BayesianHierarchy
open MathlibExt.Probability.Statistics.Bayesian

private abbrev cohort := (univ : Finset (Fin 3))

-- All pairs have posterior score one: the prior places all mass on a single shared class.
private noncomputable def tied : Model cohort where
  prior Q := if Q = ⊤ then 1 else 0
  likelihood _ := 1
  prior_nonneg _ := by split <;> simp
  likelihood_nonneg _ := zero_le_one
  evidence_pos := by simp [finiteEvidence]

private lemma score_one (K : Finset (Finset (Fin 3))) : tied.score K = 1 := by
  classical
  simp [Model.score, tied, finitePosterior, finiteEvidence]
  exact ⟨univ, by decide, fun _ _ => subset_univ _⟩

private def types (P : Finpartition cohort) (i : Fin 2) : ℕ :=
  if {0, 1} ∈ P.parts ∧ i = 0 then 3 else 1

private lemma types_ne (P : Finpartition cohort) (i : Fin 2) : types P i ≠ 0 := by
  unfold types
  split <;> decide

private noncomputable def afterPair (K : Finset (Finset (Fin 3)))
    (hk : K ∈ (⊥ : Finpartition cohort).parts.powersetCard 2) :=
  nucleotideContextTest tied (fun l => 2 ≤ l.length)
    (.merge .start (by simp) hk (by simp [score_one])) (.inl (by simp))
    types (fun P t (_ : Fin 4) (_ : Unit) => types P t) (fun _ => ()) (fun _ _ _ => 1)
    id (fun _ _ => ()) (fun _ _ i => compositeLikelihood_pos _ _ _ _
      (types_ne _ i) (fun _ => types_ne _ i) (fun _ => zero_lt_one))
    PMF.pure 1 (fun _ : Fin 1 => (0 : Fin 2)) ⟨1, by simp, by simp⟩

/-- Stopping after one merge, the tied choices `01` and `02` give type counts `(3,1)`
and `(1,1)` respectively, with flat flanks. Observing site zero gives different probabilities. -/
example :
    contextPValue (PMF.pure 1) (afterPair {{0}, {1}} (by decide)).val.2.1 (Pi.single 0 1) = 1 / 4 ∧
    contextPValue (PMF.pure 1) (afterPair {{0}, {2}} (by decide)).val.2.1 (Pi.single 0 1) = 0 := by
  have hd : piAntidiag (univ : Finset (Fin 2)) 1 = {Pi.single 0 1, Pi.single 1 1} := by
    ext v
    simp [mem_piAntidiag, Fin.sum_univ_two, funext_iff, Fin.forall_fin_two, Pi.single_apply]
    omega
  have hs (K : Finset (Finset (Fin 3))) (hk : K ∈ (⊥ : Finpartition cohort).parts.powersetCard 2)
      (i : Fin 2) : (afterPair K hk).val.2.1.score i =
        typeLikelihood (types (afterPair K hk).val.1) i := by
    rw [(afterPair K hk).property.2.1, (afterPair K hk).property.1]
    exact compositeLikelihood_of_flat _ _ _ _ (types_ne _ _) (by simp) (by simp) _
  have h₁ : ({0, 1} : Finset (Fin 3)) ∈ (afterPair {{0}, {1}} (by decide)).val.1.parts := by
    rw [(afterPair {{0}, {1}} (by decide)).property.1]; decide
  have h₂ : ({0, 1} : Finset (Fin 3)) ∉ (afterPair {{0}, {2}} (by decide)).val.1.parts := by
    rw [(afterPair {{0}, {2}} (by decide)).property.1]; decide
  have hn : ∑ i : Fin 2, (Pi.single 0 (1 : ℕ)) i = 1 := by simp
  rw [contextPValue_pure _ hn, contextPValue_pure _ hn, hd]
  norm_num [Finset.filter_insert, Finset.filter_singleton, positionalProb_single, hs,
    Fin.sum_univ_two, typeLikelihood, types, h₁, h₂]

private def sparseTypes (P : Finpartition cohort) (i : Fin 2) : ℕ :=
  if {0, 2} ∈ P.parts ∧ i = 0 then 0 else types P i

/-- A zero substitution count at `02 | 1` does not invalidate the `01 | 2` test or change
its scores. The two partitions are still tied for the first merge. -/
example :
    let test := nucleotideContextTest tied (fun l => 2 ≤ l.length)
      (.merge (K := {{0}, {1}}) .start (by simp) (by decide) (by simp [score_one]))
      (.inl (by simp)) sparseTypes (fun P t (_ : Fin 4) (_ : Unit) => types P t)
      (fun _ => ()) (fun _ _ _ => 1) id (fun _ _ => ())
      (fun _ _ i => compositeLikelihood_pos _ _ _ _ (by revert i; decide)
        (fun _ => types_ne _ i) (fun _ => zero_lt_one))
      PMF.pure 1 (fun _ : Fin 1 => (0 : Fin 2)) ⟨1, by simp, by simp⟩
    sparseTypes (afterPair {{0}, {2}} (by decide)).val.1 0 = 0 ∧
      ∀ i, test.val.2.1.score i = (afterPair {{0}, {1}} (by decide)).val.2.1.score i := by
  intro test
  constructor
  · rw [(afterPair {{0}, {2}} (by decide)).property.1]
    decide
  · intro i
    rw [test.property.2.1, (afterPair {{0}, {1}} (by decide)).property.2.1]
    congr 1

end NucleotideContextTestExamples
