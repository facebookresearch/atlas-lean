/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.Graph.HuffmanBicliqueCost

open SimpleGraph SimpleGraph.BicliqueLoads Cslib.Algorithms.Lean Finset

private def w : Fin 5 → ℕ := ![8, 4, 2, 1, 1]
private def xs : List (Fin 5) := [0, 1, 2, 3, 4]
private def result := huffman (xs.map fun v => (v, w v))

-- Huffman's successive merge weights are 2, 4, 8, 16, so the optimum is 30.
-- This certifies both an actual partition and impossibility below 30 for covers.
example : (∃ (m : ℕ) (P Q : Fin m → Finset (Fin 5)),
    (∀ i, (P i).Nonempty ∧ (Q i).Nonempty ∧
      (⊤ : SimpleGraph (Fin 5)).IsCompleteBetween (P i) (Q i)) ∧
    (∀ u v, u ≠ v → ∃! i, Across P Q i u v) ∧ (∑ v, w v * load P Q v) = 30) ∧
    ∀ (m : ℕ) (P Q : Fin m → Finset (Fin 5)), (∀ i, Disjoint (P i) (Q i)) →
      (∀ u v, u ≠ v → ∃ i, Across P Q i u v) → 30 ≤ ∑ v, w v * load P Q v := by
  have cert : result.map HuffmanTree.weightedPathLength = some 30 := by decide +kernel
  cases eq : result with
  | none => simp [eq] at cert
  | some t =>
    have out := huffman_optimal_biclique_partition xs (by decide) (by decide) w t eq
    simp only [eq, Option.map_some, Option.some.injEq] at cert; simpa only [cert] using out

-- A singleton is optimally covered by no columns, even for positive weight:
-- path cost is 0, while the encoder's separate singleton convention charges 9.
example : let xs : List (Fin 1) := [0]
    (huffman (xs.map (fun v => (v, 9)))).map (fun t => (t.weightedPathLength, t.encodedLength)) =
      some (0, 9) ∧
    ∃ (m : ℕ) (P Q : Fin m → Finset (Fin 1)), (∀ u v, u ≠ v → ∃! i, Across P Q i u v) ∧
      (∑ v, 9 * load P Q v) = 0 := by
  refine ⟨by decide +kernel, 0, Fin.elim0, Fin.elim0,
    fun u v ne => (ne (Subsingleton.elim u v)).elim, ?_⟩
  simp [load]

-- A zero-weight vertex still needs a separating column. A decision tree with two leaves
-- gives path cost 5, not the singleton cost of the one positive-weight vertex alone.
example : let xs : List (Fin 2) := [0, 1]
    let costs : Fin 2 → ℕ := ![5, 0]
    (huffman (xs.map fun v => (v, costs v))).map HuffmanTree.weightedPathLength = some 5 ∧
    ∀ (m : ℕ) (L R : Fin m → Finset (Fin 2)), (∀ i, Disjoint (L i) (R i)) →
      (∀ u v : Fin 2, u ≠ v → ∃ i, Across L R i u v) → 5 ≤ ∑ v, costs v * load L R v := by
  intro xs costs
  have h : (huffman (xs.map fun v => (v, costs v))).map HuffmanTree.weightedPathLength =
      some 5 := by
    decide +kernel
  refine ⟨h, ?_⟩
  cases ht : huffman (xs.map fun v => (v, costs v)) with
  | none => simp [ht] at h
  | some t =>
    simp only [ht, Option.map_some, Option.some.injEq] at h
    rw [← h]
    exact (huffman_optimal_biclique_partition xs (by decide) (by decide) costs t ht).2
