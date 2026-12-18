/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.BHVSquareSum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Cslib.Bioinformatics.Phylogenetics.Splits
open WantedExt.Biology.ComputationalBiology.PhylogeneticTreeSpaceWanted
open WantedExt.Biology.SquareSumDiffWanted

private def cherry : Finset (Fin 4) := {1, 2}

private theorem cherry_thick : IsThick 3 cherry := by
  unfold IsThick cherry
  decide

private noncomputable def oneSplit : TreeSpace 3 := by
  classical
  let w (s : Finset (Fin 4)) : ℝ := if s = cherry then 1 else 0
  have hpos (s : Finset (Fin 4)) : 0 < w s ↔ s = cherry := by
    by_cases h : s = cherry <;> simp [w, h]
  refine ⟨w, fun s => by unfold w; split <;> norm_num, ?_, ?_⟩
  · intro s hs
    rw [(hpos _).mp hs]
    exact cherry_thick
  · intro s t hs ht
    rw [(hpos _).mp hs, (hpos _).mp ht]
    exact Or.inr (Or.inl (Finset.disjoint_left.mpr fun j hj h => Finset.mem_compl.mp h hj))

private theorem bhvDist_self_test {n : ℕ} (x : TreeSpace n) : bhvDist x x = 0 := by
  unfold bhvDist
  have hnonneg : ∀ l ∈ {L : ℝ | ∃ (k : ℕ) (p : Fin (k + 1) → TreeSpace n),
        p 0 = x ∧ p (Fin.last k) = x ∧
        (∀ i : Fin k, SameOrthant (p i.castSucc) (p i.succ)) ∧
        L = ∑ i : Fin k, segmentLength (p i.castSucc) (p i.succ)}, 0 ≤ l := by
    rintro l ⟨k, p, _, _, _, rfl⟩
    exact Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  refine le_antisymm (csInf_le ⟨0, hnonneg⟩ ?_) (Real.sInf_nonneg hnonneg)
  exact ⟨0, fun _ => x, rfl, rfl, fun i => Fin.elim0 i, by simp⟩

-- A singleton observation with one internal edge is a non-star mean.
example : 0 < squareSumDiff (fun _ : Fin 1 => oneSplit) (meanSplits oneSplit) := by
  have hs : (meanSplits oneSplit).Nonempty := by
    refine ⟨cherry, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    change 0 < (if cherry = cherry then (1 : ℝ) else 0)
    norm_num
  refine (squareSumDiff_frechetMean 3 0 (fun _ => oneSplit) oneSplit ?_ hs).1
  intro y _
  simp [bhvDist_self_test]
  exact sq_nonneg _

private def testStar (n : ℕ) : TreeSpace n :=
  ⟨fun _ => 0, fun _ => le_rfl, fun _ h => (lt_irrefl _ h).elim,
    fun _ _ h => (lt_irrefl _ h).elim⟩

-- The square-sum expression is zero for an empty set of mean splits.
example (n : ℕ) : squareSumDiff (fun _ : Fin 1 => testStar n) (meanSplits (testStar n)) = 0 := by
  simp [squareSumDiff, meanSplits, testStar]
