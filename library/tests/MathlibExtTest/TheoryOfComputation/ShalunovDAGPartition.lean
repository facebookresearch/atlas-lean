/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.TheoryOfComputation.ShalunovDAGPartition

/-!
# Tests for Shalunov's low-degree DAG partition lemma

An eight-vertex DAG has edges one and two positions forward. Both conclusions
give numerical depth bounds for parts of size three and maximum in-degree two.
-/

namespace MathlibExtTest.TheoryOfComputation.ShalunovDAGPartition

open MetaMathlibExt.TheoryOfComputation.ShalunovDAGPartition

private def graph : Digraph (Fin 8) where
  Adj u v := u.val + 1 = v.val ∨ u.val + 2 = v.val

private lemma graph_wf : WellFounded graph.Adj :=
  (InvImage.wf Fin.val Nat.lt_wfRel.wf).mono fun u v h => by
    change u.val + 1 = v.val ∨ u.val + 2 = v.val at h
    change u.val < v.val
    omega

private lemma graph_degree :
    (∀ v, ({u | graph.Adj u v} : Set (Fin 8)).ncard ≤ 2) ∧
      ∃ v, ({u | graph.Adj u v} : Set (Fin 8)).ncard = 2 := by
  constructor
  · intro v
    let a : Fin 8 := ⟨v.val - 1, by omega⟩
    let b : Fin 8 := ⟨v.val - 2, by omega⟩
    have hsub : {u | graph.Adj u v} ⊆ ({a, b} : Set (Fin 8)) := by
      intro u hu
      change u.val + 1 = v.val ∨ u.val + 2 = v.val at hu
      rcases hu with h | h
      · exact Or.inl (Fin.ext (by dsimp [a]; omega))
      · exact Or.inr (Fin.ext (by dsimp [b]; omega))
    refine (Set.ncard_le_ncard hsub).trans ?_
    by_cases h : a = b
    · simp [h]
    · rw [Set.ncard_pair h]
  · refine ⟨2, ?_⟩
    have hpred : {u | graph.Adj u (2 : Fin 8)} = ({0, 1} : Set (Fin 8)) := by
      ext u
      change (u.val + 1 = 2 ∨ u.val + 2 = 2) ↔ u = 0 ∨ u = 1
      simp only [Fin.ext_iff]
      change (u.val + 1 = 2 ∨ u.val + 2 = 2) ↔ u.val = 0 ∨ u.val = 1
      omega
    rw [hpred, Set.ncard_pair (by decide)]

example : HasBoundedPartition graph 3 2 (fun l => l ≤ 5) := by
  obtain ⟨n, H, hsub, P, hsize, hdag, hindegree, hdepth⟩ :=
    (shalunov_dag_partition_wanted 8 2 3 graph graph_wf graph_degree
      (by decide) (by decide) (by decide)).1
  refine ⟨n, H, hsub, P, hsize, hdag, hindegree, fun p hp hn => ?_⟩
  have := hdepth p hp hn
  omega

example : HasBoundedPartition graph 3 3 (fun l => l ≤ 2) := by
  obtain ⟨n, H, hsub, P, hsize, hdag, hindegree, hdepth⟩ :=
    (shalunov_dag_partition_wanted 8 2 3 graph graph_wf graph_degree
      (by decide) (by decide) (by decide)).2
  refine ⟨n, H, hsub, P, hsize, hdag, hindegree, fun p hp hn => ?_⟩
  have := hdepth p hp hn
  omega

end MathlibExtTest.TheoryOfComputation.ShalunovDAGPartition
