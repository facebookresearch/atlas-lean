/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ClusterDeletionMemNP
import Mathlib.Tactic.FinCases

/-! # A three-vertex path needs exactly one deletion -/

namespace CSLibExtTest.Complexity.NPComplete.ClusterDeletionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ClusterDeletion

private abbrev path (k : ℕ) : ClusterDeletionInstance := (3, [(0, 1), (2, 1)], k)

private theorem no : clusterDeletionDec (bitEncode (path 0)) = false := by
  simp only [clusterDeletionDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, H, hsub, hK, hc⟩
  have keep {a b : Fin 3} (h : (Graph (path 0)).Adj a b) : H.Adj a b := by
    by_contra hn
    have hp := (Set.ncard_pos (Set.toFinite ((Graph (path 0)).edgeSet \ H.edgeSet))).mpr
      ⟨s(a, b), h, hn⟩
    exact hp.not_ge hK
  have h₁ : (Graph (path 0)).Adj 0 1 := by simp [Graph, path, Cslib.Complexity.Karp.edgeGraph]
  have h₂ : (Graph (path 0)).Adj 2 1 := by simp [Graph, path, Cslib.Complexity.Karp.edgeGraph]
  have h := hsub (hc 0 2 (by decide) ((keep h₁).reachable.trans (keep h₂).reachable.symm))
  simp [Graph, path, Cslib.Complexity.Karp.edgeGraph] at h

private theorem yes : clusterDeletionDec (bitEncode (path 1)) = true := by
  simp only [clusterDeletionDec, bitDecode_bitEncode, decide_eq_true_eq]
  let H := Cslib.Complexity.Karp.edgeGraph 3 [(0, 1)]
  refine ⟨by simp [WellFormed], H, ?_, ?_, ?_⟩
  · intro a b h
    exact ⟨h.ne, h.2.imp (fun he => List.mem_cons.mpr (Or.inl (List.mem_singleton.mp he)))
      (fun he => List.mem_cons.mpr (Or.inl (List.mem_singleton.mp he)))⟩
  · have hs : (Graph (path 1)).edgeSet \ H.edgeSet ⊆ {s((2 : Fin 3), 1)} := by
      intro z
      induction z using Sym2.ind with
      | mk a b =>
        fin_cases a <;> fin_cases b <;>
          simp [Graph, path, H, Cslib.Complexity.Karp.edgeGraph]
    exact (Set.ncard_le_ncard hs).trans_eq (Set.ncard_singleton _)
  · intro a b hne hr
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => exact (hne rfl).elim
    | @tail u v _ huv ih =>
      by_cases h : a = u
      · exact h.symm ▸ huv
      · have hau := ih h
        simp only [H, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
          List.mem_singleton, Prod.mk.injEq] at hau huv
        exact (hne (Fin.ext (by omega))).elim

-- The same polynomial-time verifier accepts a short witness at budget one and none at zero.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    ∀ k ∈ [0, 1], (∃ w : List Bool, w.length ≤ p.eval (bitEncode (path k)).length ∧
      R (bitEncode (path k), w) = true) ↔ k = 1 := by
  obtain ⟨p, R, hR, h⟩ := clusterDeletion_mem_NP
  refine ⟨p, R, hR, fun k hk => ?_⟩
  rw [← h]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl <;> simp [yes, no]

end CSLibExtTest.Complexity.NPComplete.ClusterDeletionMemNP
