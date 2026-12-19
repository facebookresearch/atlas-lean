/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.PlantedCliqueUniqueness

open Filter MeasureTheory SimpleGraph
open scoped Topology

private abbrev uniqueLargest {n : ℕ} (S : Finset (Fin n)) : Set (SimpleGraph (Fin n)) :=
  {G | G.IsClique (S : Set (Fin n)) ∧ ∀ Q : Finset (Fin n),
    G.IsClique (Q : Set (Fin n)) → Q ≠ S → Q.card < S.card}

-- Plant exactly ⌈√n⌉ vertices, not a positive fraction of the entire graph.
private lemma threshold_fits (n : ℕ) : ⌈Real.sqrt n⌉₊ ≤ n := by
  apply Nat.ceil_le.mpr
  rw [Real.sqrt_le_self_iff]
  cases n <;> simp

private noncomputable def thresholdSet (n : ℕ) : Finset (Fin n) :=
  Finset.univ.map (Fin.castLEEmb (threshold_fits n))

example : Tendsto (fun n => ((plantedCliqueModel n).conditionalLaw (thresholdSet n)).toMeasure.real
    (uniqueLargest (thresholdSet n))) atTop (𝓝 1) := by
  apply plantedCliqueModel_unique_largest_clique (ε := 1) zero_lt_one
  exact .of_forall fun n => by simpa [thresholdSet] using Nat.le_ceil (Real.sqrt n)

-- A competing clique of the same size rules out uniqueness even if neither can be enlarged.
private def twoEdges : SimpleGraph (Fin 3) :=
  completeBipartiteGraph (Fin 1) (Fin 2) |>.map finSumFinEquiv.toEmbedding

example : twoEdges ∉ uniqueLargest ({0, 1} : Finset (Fin 3)) := by
  intro h
  have hQ : twoEdges.IsClique (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
    simp only [Finset.coe_insert, Finset.coe_singleton, isClique_pair]
    intro _
    exact ⟨by decide, .inl 0, .inr 1, by simp, rfl, rfl⟩
  exact (by decide : ¬ ({0, 2} : Finset (Fin 3)).card < ({0, 1} : Finset (Fin 3)).card)
    (h.2 {0, 2} hQ (by decide))
