/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.BicliqueCoverLoads
import Mathlib.Tactic.NormNum

open SimpleGraph SimpleGraph.BicliqueLoads Finset

-- At n=20 the exact capacity is 88, with twelve loads 4 and eight loads 5.
-- The lower bound holds for all covers, not only for the partition attaining it.
example : ∃ (m : ℕ) (P Q : Fin m → Finset (Fin 20)) (short : Finset (Fin 20)),
    (∀ i, (P i).Nonempty ∧ (Q i).Nonempty ∧
      (⊤ : SimpleGraph (Fin 20)).IsCompleteBetween (P i) (Q i)) ∧
    (∀ u v, u ≠ v → ∃! i, Across P Q i u v) ∧ short.card = 12 ∧ shortᶜ.card = 8 ∧
    (∀ v, load P Q v = if v ∈ short then 4 else 5) ∧ (∑ i, ((P i).card + (Q i).card)) = 88 ∧
    ∀ (j : ℕ) (L R : Fin j → Finset (Fin 20)), (∀ i, Disjoint (L i) (R i)) →
      (∀ u v, u ≠ v → ∃ i, Across L R i u v) → 88 ≤ ∑ i, ((L i).card + (R i).card) := by
  obtain ⟨m, P, Q, S, side, sep, cnt, profile, sum, least⟩ :=
    exact_capacity (V := Fin 20) 4 (by decide) (by decide)
  norm_num at cnt sum
  have val : (∑ i, ((P i).card + (Q i).card)) = 88 := by omega
  rw [val] at least
  exact ⟨m, P, Q, S, side, sep, cnt, by simp [Finset.card_compl, cnt], profile, val, least⟩

private def quota : Fin 5 → ℕ := ![1, 2, 3, 4, 4]
private def smaller : Fin 5 → ℕ := ![1, 2, 3, 3, 4]
private abbrev Fits (l : Fin 5 → ℕ) := ∃ (m : ℕ) (P Q : Fin m → Finset (Fin 5)),
  (∀ i, (P i).Nonempty ∧ (Q i).Nonempty ∧ (⊤ : SimpleGraph (Fin 5)).IsCompleteBetween (P i) (Q i)) ∧
  (∀ u v, u ≠ v → ∃! i, Across P Q i u v) ∧ ∀ v, load P Q v ≤ l v

-- A nonuniform budget that just fits, and one that fails after decreasing only one entry.
example : Fits quota ∧ ¬Fits smaller := by
  constructor
  · apply (partition_budget_iff quota).mpr; norm_num [quota, Fin.sum_univ_succ]
  · intro h; have impossible := (partition_budget_iff smaller).mp h
    norm_num [smaller, Fin.sum_univ_succ] at impossible

-- Two disjoint edges have a one-column bipartite covering even though the full
-- cross product of the shores is NOT a subgraph. Alon's local independence
-- bound is sharp here: n=4 and the independent sets have size at most 2.
private def matching4 : SimpleGraph (Fin 4) := fromRel fun i j =>
  (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3)
private instance : DecidableRel matching4.Adj := by unfold matching4; infer_instance
private def left (_ : Fin 1) : Finset (Fin 4) := {0, 2}
private def right (_ : Fin 1) : Finset (Fin 4) := {1, 3}

example : (¬matching4.IsCompleteBetween (left 0) (right 0)) ∧
    (∑ v : Fin 4, (1 : ℝ) / (2 * 2 ^ load left right v)) = 1 ∧
    (∑ _ : Fin 4, Real.logb 2 ((4 : ℝ) / 2)) ≤ ∑ v, (load left right v : ℝ) := by
  have dis : ∀ i, Disjoint (left i) (right i) := by decide +kernel
  have hit : ∀ u v, matching4.Adj u v → ∃ i, Across left right i u v := by
    unfold Across; decide +kernel
  have bound : ∀ S : Finset (Fin 4), matching4.IsIndepSet (S : Set _) → ∀ v ∈ S, S.card ≤ 2 := by
    decide +kernel
  have a :=
    (local_independence_capacity left right matching4 dis hit (fun _ => 2) (by decide) bound).2
  have profile : ∀ v, load left right v = 1 := by decide +kernel
  refine ⟨fun h => (by decide : ¬matching4.Adj 0 3)
    (h (by decide : 0 ∈ left 0) (by decide : 3 ∈ right 0)), ?_, ?_⟩
  · simp_rw [profile]; norm_num
  · simpa using a

-- The two bit positions cover K₄ with optimal total capacity 8, but both
-- columns separate 0 from 3. The partition result improves or preserves loads,
-- not the number of columns. Its applicability does not presuppose unique edges.
private def bitL (i : Fin 2) : Finset (Fin 4) := if i = 0 then {0, 1} else {0, 2}
private def bitR (i : Fin 2) : Finset (Fin 4) := if i = 0 then {2, 3} else {1, 3}

example : (∀ i : Fin 2, Across bitL bitR i 0 3) ∧
    (∑ v, (1 : ℝ) / 2 ^ load bitL bitR v) = 1 ∧
    ∃ (m : ℕ) (P Q : Fin m → Finset (Fin 4)),
      (∀ u v, u ≠ v → ∃! i, Across P Q i u v) ∧ ∀ v, load P Q v ≤ 2 := by
  have dis : ∀ i, Disjoint (bitL i) (bitR i) := by decide +kernel
  have hit : ∀ u v : Fin 4, u ≠ v → ∃ i, Across bitL bitR i u v := by unfold Across; decide +kernel
  have tight := capacity_equality_loads bitL bitR dis hit 2 (by decide +kernel)
  obtain ⟨m, P, Q, _, unique, cap⟩ := pareto_partition bitL bitR dis hit
  refine ⟨by unfold Across; decide +kernel, tight.1, m, P, Q, unique, fun v => ?_⟩
  exact (cap v).trans_eq ((by decide +kernel : ∀ v, load bitL bitR v = 2) v)
