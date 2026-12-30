/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.RamseyGraphDistinctInducedSizesErdosProblem636
import MathlibExt.GraphTheory.RamseyInducedSizes.AugmentEdges
import MathlibExt.GraphTheory.RamseyInducedSizes.FirstExposure
import MathlibExt.GraphTheory.RamseyInducedSizes.NestedSamples
import MathlibExt.GraphTheory.RamseyInducedSizes.PairAnticoncentration
import MathlibExt.GraphTheory.RamseyInducedSizes.LinearRichSet
import MathlibExt.GraphTheory.RamseyInducedSizes.ThreeDegreeMatching
import MathlibExt.GraphTheory.RamseyInducedSizes.TwoOrders
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum

/-!
# Finite sampling checks for induced-size counts

Of the six two-element samples from four vertices paired consecutively, four split both pairs
and two split neither. The former form one cell, with four possible endpoint orientations.
-/

namespace MathlibExtTest.GraphTheory.RamseyInducedSizes

open Finset MathlibExt.GraphTheory.RamseyInducedSizes

private def pairs : Finset (Finset (Fin 4)) := {{0, 1}, {2, 3}}

example : ((univ.powersetCard 2).filter fun x => splitCount pairs x = 2).card = 4 := by decide

example : ((univ.powersetCard 2).filter fun x => splitCount pairs x = 0).card = 2 := by decide

example : pairCell pairs {0, 3} = (pairs, ∅) := by decide

example : pairCell pairs {0, 1} = (∅, {0, 1}) := by decide

example : pairSplitRate 4 2 = 2 / 3 := by norm_num [pairSplitRate]

private def weight (v : Fin 4) : ℤ := (v.val % 2 : ℕ)

example : ((univ.powersetCard 2).filter fun x => ∑ v ∈ x, weight v = 1).card = 4 := by decide

example : ((univ.powersetCard 2).filter fun x => ∑ v ∈ x, weight v = 2).card = 1 := by decide

example : Real.sqrt (pairs.card * pairSplitRate 4 2) *
    (((univ.powersetCard 2).filter fun x => ∑ v ∈ x, weight v = 1).card : ℝ) ≤
      10 * ((univ : Finset (Fin 4)).powersetCard 2).card := by
  apply weight_atom_bound univ pairs weight (by decide) (by decide) 1
  · exact fun _ _ => subset_univ _
  · change ∀ a ∈ pairs, ∀ b ∈ pairs, a ≠ b → Disjoint a b
    decide
  · decide

private def realized : Finset (ℕ × ℕ) := {(2, 0), (2, 1)}

-- Both indices use column 2, so the factor of two in the count is necessary.
example : (({1, 2} : Finset ℕ).card : ℝ) * 2 ≤ 2 * realized.card := by
  apply count_two_columns realized {1, 2} id (2 * ·) (fun _ _ _ _ h => h)
    (fun i _ j _ h => by dsimp only at h; omega)
  have hcols : ∀ i ∈ ({1, 2} : Finset ℕ),
      2 ≤ (realized.filter fun x => x.1 = i).card ∨
      2 ≤ (realized.filter fun x => x.1 = 2 * i).card := by decide
  intro i hi
  obtain h | h := hcols i hi
  · exact Or.inl (by exact_mod_cast h)
  · exact Or.inr (by exact_mod_cast h)

private abbrev matchingGraph : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun a b => a.val / 2 = b.val / 2

example : common matchingGraph univ {0} = {1} := by decide

example : disagreements matchingGraph univ {0} {1} = {0, 1} := by decide

-- Each vertex has one neighbour and three non-neighbours. Equality at the cutoff is not bad.
example : RichOn matchingGraph univ 1 4 0 := by unfold RichOn; decide

example : ¬RichOn matchingGraph univ 1 3 3 := by unfold RichOn; decide

example : (poorCommon matchingGraph univ 4 2).card = 6 := by decide

private abbrev petalGraph : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun u v => (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 3)

-- The two petals have different cross-edge counts but the same augmented edge count.
example : entries petalGraph.Adj {0} {1, 2} = 0 ∧ entries petalGraph.Adj {0} {3, 4} = 1 := by decide

example : edgesIn petalGraph {0, 1, 2} = 1 ∧ edgesIn petalGraph {0, 3, 4} = 1 := by
  have h₁ := twice_edgesIn petalGraph {0, 1, 2}
  have h₂ := twice_edgesIn petalGraph {0, 3, 4}
  rw [show entries petalGraph.Adj {0, 1, 2} {0, 1, 2} = 2 by decide] at h₁
  rw [show entries petalGraph.Adj {0, 3, 4} {0, 3, 4} = 2 by decide] at h₂
  omega

-- The four independent petal vertices have equal but separated neighbourhoods in the reservoir.
private abbrev bipartiteTest : SimpleGraph (Fin 8) := SimpleGraph.fromRel fun p u =>
  (p = 4 ∧ u < 2) ∨ (p = 5 ∧ (u = 2 ∨ u = 3)) ∨ (p = 6 ∧ (u = 0 ∨ u = 2)) ∨
    (p = 7 ∧ (u = 1 ∨ u = 3))

private def reservoir : Finset (Fin 8) := {0, 1, 2, 3}
private def petalVertices : Finset (Fin 8) := {4, 5, 6, 7}

example : ∀ u ∈ petalVertices, entries bipartiteTest.Adj {u} reservoir = 2 := by decide

example : ∀ u ∈ petalVertices, ∀ v ∈ petalVertices, u ≠ v →
    2 ≤ (disagreements bipartiteTest reservoir {u} {v}).card := by decide

example (D : Finset (Fin 8)) (hD : D ⊆ petalVertices) {u : Fin 8} (hu : u ∈ petalVertices) :
    entries bipartiteTest.Adj {u} D = 0 := by
  have hnone : ∀ a ∈ petalVertices, ∀ b ∈ petalVertices, ¬bipartiteTest.Adj a b := by decide
  have hempty : D.filter (bipartiteTest.Adj u) = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv =>
    hnone u hu v (hD (mem_filter.mp hv).1) (mem_filter.mp hv).2
  simp only [entries_eq_sum, sum_singleton, hempty, card_empty]

example {D : Finset (Fin 8)} (hD : D ∈ reservoir.powersetCard 2) :
    ((reservoir.powersetCard 3).filter (D ⊆ ·)).card = 2 := by
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hD
  rw [card_filter_powersetCard_subset D reservoir 3 hsub (by omega), hcard]
  decide

example : (∑ R ∈ reservoir.powersetCard 3, ((R.powersetCard 2).filter (0 ∈ ·)).card) =
    ((reservoir.powersetCard 2).filter (0 ∈ ·)).card * 2 := by
  simpa [reservoir] using two_stage_count reservoir (by decide : 2 ≤ 3) (0 ∈ ·)

open MathlibExt.GraphTheory.RamseyGraphDistinctInducedSizesErdosProblem636Wanted

private theorem distinct_eq_ordered {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    distinctInducedSizes G = ((univ : Finset (Finset (Fin n))).image
      (fun U => (U.card, entries G.Adj U U / 2))).card := by
  classical
  apply congrArg card
  apply image_congr
  intro U _
  change (U.card, edgesIn G U) = (U.card, entries G.Adj U U / 2)
  apply congrArg (Prod.mk U.card)
  have h := twice_edgesIn G U
  omega

private abbrev oneEdge : SimpleGraph (Fin 3) := SimpleGraph.fromRel (fun u v => u = 0 ∧ v = 1)

-- Both edgeless and one-edge pairs occur on two vertices; their vertex counts coincide.
example : distinctInducedSizes oneEdge = 5 := by rw [distinct_eq_ordered]; decide

example : distinctInducedSizes (⊥ : SimpleGraph (Fin 3)) = 4 := by rw [distinct_eq_ordered]; decide

-- At the concrete Ramsey constant 2, the five-halves bound eventually exceeds n².
example : ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
    (G.cliqueNum : ℝ) < 2 * Real.log n → (G.indepNum : ℝ) < 2 * Real.log n →
    n ^ 2 < distinctInducedSizes G := by
  obtain ⟨c,hc,h⟩ := ramseyGraphManyInducedSizes_holds 2 (by norm_num)
  have hroot := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h,hroot.eventually_gt_atTop (1 / c),Filter.eventually_ge_atTop 1] with
    n hG hlim hn G hcl hin
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlarge := (div_lt_iff₀ hc).mp (show 1 / c < Real.sqrt n from hlim)
  have hbound := hG G hcl hin
  rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add hn', Real.rpow_two,
    ← Real.sqrt_eq_rpow] at hbound
  exact_mod_cast (by linarith only [hbound,mul_lt_mul_of_pos_left hlarge (sq_pos_of_pos hn')] :
    (n : ℝ) ^ 2 < distinctInducedSizes G)

end MathlibExtTest.GraphTheory.RamseyInducedSizes
