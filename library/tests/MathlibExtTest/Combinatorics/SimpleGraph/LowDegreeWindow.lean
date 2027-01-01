/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.LowDegreeWindow
import MathlibExt.Combinatorics.SimpleGraph.RandomGraphNoIsolated
import Mathlib.Tactic.NormNum

/-! # Exact four-vertex checks and a positive-degree critical window -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Topology unitInterval
open MathlibExt.Combinatorics.RandomGraphLowDegree
open MathlibExt.Combinatorics.RamseyErdosLowerBound
open MathlibExt.Probability.Combinatorics.RandomSubset
open StatMech.Percolation (binomialOffspringPMF)
namespace MathlibExtTest.LowDegreeWindow

private def half : I := ⟨1 / 2, by norm_num, by norm_num⟩
private abbrev μ := randomSubsetLaw (fun _ : Pair 4 ↦ half)
private lemma single (i : Fin 4) : μ.real {w | i ∈ low w 1} = 1 / 2 := by
  rw [one_vertex]; norm_num [binTail, binomialOffspringPMF, half, sum_range_succ, Nat.choose]

-- Each of two marked vertices has two exterior edges. For $d=1$ their exterior
-- binomial tail is $3/4$; suppressing their shared edge costs a factor $1/2$.
example : 9 / 32 ≤ μ.real {w | (0 : Fin 4) ∈ low w 1 ∧ (1 : Fin 4) ∈ low w 1} ∧
    μ.real {w | (0 : Fin 4) ∈ low w 1 ∧ (1 : Fin 4) ∈ low w 1} ≤ 9 / 16 := by
  have h := marked_bounds ({0, 1} : Finset (Fin 4)) 1 half
  norm_num [insert_subset_iff, singleton_subset_iff, binTail, binomialOffspringPMF, half,
    sum_range_succ, Nat.choose] at h; exact h

-- The positive shared-edge dependence raises the variance from one to 7/4.
example : μ.real {w | (0 : Fin 4) ∈ low w 1 ∧ (1 : Fin 4) ∈ low w 1} = 5 / 16 ∧
    (∫ w, ((low w 1).card : ℝ) ∂μ) = 2 ∧ variance (fun w ↦ ((low w 1).card : ℝ)) μ = 7 / 4 := by
  have joint := pair_covariance (0 : Fin 4) 1 (by decide) half 1
  change μ.real _ - μ.real _ * μ.real _ = _ at joint
  rw [single, single] at joint; norm_num [half, binomialOffspringPMF, Nat.choose] at joint
  have mv := mean_variance 2 1 half
  norm_num [binTail, binomialOffspringPMF, half, sum_range_succ, Nat.choose] at mv
  refine ⟨?_, mv⟩; linarith only [joint]

-- Exactly ten of the 64 graphs have minimum degree at least two. These are the
-- complements of the empty matching, the six single edges and three perfect matchings.
private def neighbors (w : Pair 4 → Bool) (i : Fin 4) :=
  univ.filter fun j ↦ (if h : i ≠ j then w ⟨{i, j}, card_pair h⟩ else false) = true
private lemma neighbors_eq (w : Pair 4 → Bool) (i : Fin 4) :
    (neighbors w i).card = (pairGraph w).degree i := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext j
  rw [SimpleGraph.mem_neighborFinset]
  by_cases e : i = j
  · subst j; simp [neighbors]
  · simp [neighbors, pairGraph, e]
private def bits (s : Finset (Pair 4)) (e : Pair 4) := decide (e ∈ s)
private def good := (univ : Finset (Pair 4)).powerset.filter fun s ↦
  (univ.filter fun i : Fin 4 ↦ (neighbors (bits s) i).card < 2).card = 0
private lemma good_card : good.card = 10 := by decide +kernel
example : μ.real {w | 2 ≤ (pairGraph w).minDegree} = 5 / 32 := by
  classical
  have test (s : Finset (Pair 4)) : s ∈ good ↔ 2 ≤ (pairGraph (bits s)).minDegree := by
    simp only [good, mem_filter, mem_powerset, subset_univ, true_and, card_eq_zero,
      filter_eq_empty_iff, mem_univ, true_implies, neighbors_eq, not_lt]
    exact ⟨(pairGraph _).le_minDegree_of_forall_le_degree 2,
      fun h i ↦ h.trans ((pairGraph _).minDegree_le_degree i)⟩
  have eq : {w : Pair 4 → Bool | 2 ≤ (pairGraph w).minDegree} = (↑(good.image bits) : Set _) := by
    ext w; constructor
    · intro h; let s := univ.filter fun e ↦ w e = true
      have e : bits s = w := by funext i; cases h : w i <;> simp [bits, s, h]
      exact mem_image.mpr ⟨s, (test _).mpr (e ▸ h), e⟩
    · intro hw; obtain ⟨s, hs, rfl⟩ := mem_image.mp hw; exact (test s).mp hs
  have inj : Function.Injective bits := by
    intro a b h; ext i; have e := congrFun h i; simpa [bits] using e
  have atom (w : Pair 4 → Bool) : μ.real {w} = 1 / 64 := by
    rw [randomSubsetLaw_real_singleton]
    have e (i) : (if w i then (half : ℝ) else 1 - half) = 1 / 2 := by cases w i <;> norm_num [half]
    simp only [e, prod_const, card_univ, Fintype.card_finset_len, Fintype.card_fin]
    norm_num [Nat.choose]
  rw [eq, ← sum_measureReal_singleton]
  simp [atom, card_image_of_injective _ inj, good_card]; norm_num

-- At degree two and offset zero the limiting Poisson mean is 1/2, not 1.
example : ∃ p : ℕ → I, Tendsto (fun n ↦ (randomSubsetLaw (fun _ : Pair n ↦ p n)).real
    {w | 3 ≤ (pairGraph w).minDegree}) atTop (𝓝 (Real.exp (-(1 / 2)))) ∧
    Tendsto (fun n ↦ (randomSubsetLaw (fun _ : Pair n ↦ p n)).real {w | (low w 2).card = 1})
      atTop (𝓝 (Real.exp (-(1 / 2)) / 2)) := by
  obtain ⟨p, _, hw⟩ := window_sequence 2 0
  refine ⟨p, ?_, ?_⟩
  · simpa [Nat.factorial] using min_degree_window p 2 0 hw
  · have h := low_poisson p 2 0 hw 1
    norm_num [Nat.factorial] at h ⊢; simpa [div_eq_mul_inv] using h


-- Compare the new degree-zero, zero-count event to the existing no-isolates API on
-- the same sample, then obtain this common limit directly from the existing theorem.
private lemma noIsolates {n : ℕ} :
    {w : Pair n → Bool | (low w 0).card = 0} = {w | ∀ i, ∃ j, (pairGraph w).Adj i j} := by
  ext w
  simp only [Set.mem_ofPred_eq, low, card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies,
    not_le]
  exact forall_congr' (fun i => (pairGraph w).degree_pos_iff_exists_adj i)

open MathlibExt.Combinatorics.SimpleGraph.RandomGraphConnectivityWanted in
example (p : ℕ → I) (c : ℝ)
    (h : Tendsto (fun n : ℕ => (n : ℝ) * p n - Real.log n) atTop (𝓝 c)) :
    Tendsto (fun n => (randomSubsetLaw (fun _ : Pair n => p n)).real
      {w | (low w 0).card = 0}) atTop (𝓝 (Real.exp (-Real.exp (-c)))) := by
  simpa only [noIsolates] using tendsto_measureReal_no_isolated c p h

-- Minimum degree of the empty graph is zero by convention. There are nevertheless
-- no low-degree vertices. The minimum-degree reduction only needs equality eventually.
example (w : Pair 0 → Bool) : (low w 0).card = 0 ∧ (pairGraph w).minDegree = 0 := by
  simp [low, SimpleGraph.minDegree_of_subsingleton]

-- The distinct-vertex covariance formula is not the diagonal variance term.
example : μ.real {w | (0 : Fin 4) ∈ low w 1 ∧ (0 : Fin 4) ∈ low w 1} -
    μ.real {w | (0 : Fin 4) ∈ low w 1} ^ 2 = 1 / 4 := by
  simp only [and_self, single]; norm_num

end MathlibExtTest.LowDegreeWindow
