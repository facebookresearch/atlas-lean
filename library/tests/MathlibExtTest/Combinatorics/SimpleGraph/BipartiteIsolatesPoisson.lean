/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.BipartiteIsolatesPoisson
import MathlibExt.Combinatorics.SimpleGraph.RandomGraphIsolatedVertices
import MathlibExt.InformationTheory.MeasurePinsker
import Mathlib.Tactic.NormNum

/-! # Finite shared-edge effects and the bipartite isolate limit -/

open MeasureTheory ProbabilityTheory Filter Set
open MathlibExt.Combinatorics.BipartiteIsolates MathlibExt.Probability.Combinatorics.RandomSubset
open MathlibExt.Probability.TotalVariationDistance
open MathlibExt.Combinatorics.SimpleGraph.RandomGraphIsolatedVertices
open scoped unitInterval Topology
noncomputable section
namespace MathlibExtTest.BipartiteIsolates

private def half : I := ⟨1 / 2, by norm_num, by norm_num⟩
private def joint (m n : ℕ) (p : I) := (randomSubsetLaw (fun _ : Fin m × Fin n ↦ p)).map counts
private instance (m n : ℕ) (p : I) : IsProbabilityMeasure (joint m n p) := by
  unfold joint; infer_instance
private def D : Set (ℕ × ℕ) := {(0, 0)} ∪ {(1, 1)}

-- In the one-edge graph the counts agree identically. Under two independent
-- views of that edge they disagree with probability 2p(1-p), attaining the bound.
example (p : I) : totalVariationDist (joint 1 1 p)
    ((binomial 1 (emptyProb p 1)).prod (binomial 1 (emptyProb p 1))) = 2 * (p : ℝ) * (1 - p) := by
  let B := binomial 1 (emptyProb p 1)
  have a : (joint 1 1 p).real D = 1 := by
    rw [joint, map_measureReal_apply (measurable_of_finite _) (Set.to_countable D).measurableSet]
    rw [show counts ⁻¹' D = (Set.univ : Set (Fin 1 × Fin 1 → Bool)) by
      ext w; simpa [D, or_comm] using
        (by decide +kernel : ∀ w : Fin 1 × Fin 1 → Bool, counts w = (0, 0) ∨ counts w = (1, 1)) w]
    simp
  have b : (B.prod B).real D = (p : ℝ) ^ 2 + (1 - p) ^ 2 := by
    have dis : Disjoint ({(0, 0)} : Set (ℕ × ℕ)) {(1, 1)} := by simp
    rw [D, measureReal_union dis (measurableSet_singleton _)]
    simp_rw [← Set.singleton_prod_singleton, measureReal_prod_prod]
    simp [B, emptyProb, pow_two]
  apply le_antisymm
  · simpa [joint] using decoupling (m := 1) (n := 1) (by decide) (by decide) p
  · have h := MathlibExt.InformationTheory.MeasurePinsker.abs_sub_le_totalVariationDist
      (μ := joint 1 1 p) (ν := B.prod B) (Set.to_countable D).measurableSet
    rw [a, b] at h; apply le_trans _ h; exact (le_abs_self _).trans_eq' (by ring)

private abbrev E := Fin 2 × Fin 2
-- Exhaust all sixteen matrices. Seven have both counts zero, whereas taking the
-- product of the two binomial marginal void probabilities would give 81/256.
example : (joint 2 2 half).real {(0, 0)} = 7 / 16 ∧
    ((binomial 2 (emptyProb half 2)).prod (binomial 2 (emptyProb half 2))).real {(0, 0)}
      = 81 / 256 := by
  constructor
  · let P := randomSubsetLaw (fun _ : E ↦ half)
    let s := Finset.univ.filter fun w : E → Bool ↦ counts w = (0, 0)
    have card : s.card = 7 := by decide +kernel
    have atom (w : E → Bool) : P.real {w} = 1 / 16 := by
      rw [randomSubsetLaw_real_singleton]
      have e (i) : (if w i then (half : ℝ) else 1 - half) = 1 / 2 := by
        cases w i <;> norm_num [half]
      simp only [e, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      norm_num
    rw [joint, map_measureReal_apply (measurable_of_finite _) (measurableSet_singleton _)]
    change P.real _ = 7 / 16
    rw [show counts ⁻¹' {(0, 0)} = (s : Set (E → Bool)) by ext; simp [s],
      ← sum_measureReal_singleton]
    simp [atom, card]; norm_num
  · rw [← Set.singleton_prod_singleton, measureReal_prod_prod]; norm_num [emptyProb, half]

-- A rectangular input distinguishes row and column counts. The factor q at their
-- intersection is counted once, not twice. Here the finite TV bound is 3/8.
example : covariance (fun w : Fin 2 × Fin 3 → Bool ↦ ((counts w).1 : ℝ))
    (fun w ↦ ((counts w).2 : ℝ)) (randomSubsetLaw fun _ ↦ half) = 3 / 16 := by
  rw [count_covariance (by decide) (by decide)]; norm_num [half]

-- Every real offset is an actual admissible sequence, and the no-isolate event
-- is stated directly on the adjacency matrix without assuming a matching law.
example (c : ℝ) : ∃ p : ℕ → I, (∀ᶠ n : ℕ in atTop, (p n : ℝ) = (Real.log n + c) / n) ∧
    Tendsto (fun n : ℕ ↦ (randomSubsetLaw (fun _ : Fin n × Fin n ↦ p n)).real
      {w | (∀ i, ∃ j, w (i, j) = true) ∧ ∀ j, ∃ i, w (i, j) = true})
      atTop (𝓝 (Real.exp (-2 * Real.exp (-c)))) := by
  obtain ⟨p, h⟩ := exists_prob_eventually_eq c
  exact ⟨p, h, critical_void c p (tendsto_mul_sub_log_of_eventually_eq c _ h)⟩

end MathlibExtTest.BipartiteIsolates
