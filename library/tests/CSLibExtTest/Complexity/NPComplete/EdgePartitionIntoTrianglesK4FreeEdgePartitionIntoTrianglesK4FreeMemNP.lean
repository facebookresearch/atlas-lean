/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.EdgePartitionIntoTrianglesK4FreeEdgePartitionIntoTrianglesK4FreeMemNP

/-!
# Certificates for triangle edge partitions in K₄-free graphs

The NP verifier has a bounded certificate for a triangle. It rejects bounded certificates for a
path, two triangles forced to share an edge, a graph with a 4-clique, malformed edge lists, and
a truncated input.
-/

namespace CSLibExtTest.Complexity.NPComplete.EdgePartitionIntoTrianglesK4Free

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open EdgePartitionIntoTriangles (EdgePartitionIntoTrianglesInstance Graph
  EdgePartitionIntoTrianglesFeasible)
open EdgePartitionIntoTrianglesK4Free

private abbrev triangle : EdgePartitionIntoTrianglesInstance := (3, [(0, 1), (1, 2), (2, 0)])

private abbrev path : EdgePartitionIntoTrianglesInstance := (3, [(0, 1), (1, 2)])

private abbrev sharedEdge : EdgePartitionIntoTrianglesInstance :=
  (4, [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3)])

private abbrev completeFour : EdgePartitionIntoTrianglesInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])

private theorem graph_adj (i : EdgePartitionIntoTrianglesInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔
      u ≠ v ∧ ((u.val, v.val) ∈ i.2 ∨ (v.val, u.val) ∈ i.2) :=
  SimpleGraph.fromRel_adj _ _ _

private theorem accepts_triangle : edgePartitionIntoTrianglesK4FreeDec (bitEncode triangle) := by
  let : DecidableRel (Graph triangle).Adj := fun u v =>
    decidable_of_iff _ (graph_adj triangle u v).symm
  have hw : WellFormed triangle :=
    ⟨by unfold EdgePartitionIntoTriangles.WellFormed; decide,
      SimpleGraph.cliqueFree_of_card_lt (by simp)⟩
  have hf : EdgePartitionIntoTrianglesFeasible triangle := by
    refine ⟨{Finset.univ}, by decide, fun u v _ => ⟨Finset.univ, by simp, fun t ht => ?_⟩⟩
    simpa using ht.1
  simp [edgePartitionIntoTrianglesK4FreeDec, hw, hf]

private theorem rejects_ill_formed (i : EdgePartitionIntoTrianglesInstance)
    (hi : ¬ WellFormed i) : ¬ edgePartitionIntoTrianglesK4FreeDec (bitEncode i) := by
  simp [edgePartitionIntoTrianglesK4FreeDec, hi]

set_option synthInstance.maxSize 4096 in
private theorem rejects_path : ¬ edgePartitionIntoTrianglesK4FreeDec (bitEncode path) := by
  let : DecidableRel (Graph path).Adj := fun u v =>
    decidable_of_iff _ (graph_adj path u v).symm
  have hf : ¬ EdgePartitionIntoTrianglesFeasible path := by
    rintro ⟨T, hT, hcov⟩
    obtain ⟨t, ⟨ht, -, -⟩, -⟩ := hcov 0 1 ((graph_adj _ _ _).mpr (by decide))
    have hnone : ∀ t : Finset (Fin 3), ¬ (Graph path).IsNClique 3 t := by decide
    exact hnone t (hT t ht)
  simp [edgePartitionIntoTrianglesK4FreeDec, hf]

set_option synthInstance.maxSize 4096 in
private theorem rejects_sharedEdge :
    ¬ edgePartitionIntoTrianglesK4FreeDec (bitEncode sharedEdge) := by
  let : DecidableRel (Graph sharedEdge).Adj := fun u v =>
    decidable_of_iff _ (graph_adj sharedEdge u v).symm
  have hf : ¬ EdgePartitionIntoTrianglesFeasible sharedEdge := by
    rintro ⟨T, hT, hcov⟩
    obtain ⟨s, ⟨hs, h0s, h2s⟩, -⟩ := hcov 0 2 ((graph_adj _ _ _).mpr (by decide))
    obtain ⟨t, ⟨ht, h0t, h3t⟩, -⟩ := hcov 0 3 ((graph_adj _ _ _).mpr (by decide))
    have hs' : ∀ s : Finset (Fin 4), (Graph sharedEdge).IsNClique 3 s → 0 ∈ s → 2 ∈ s →
        s = {0, 1, 2} := by decide
    have ht' : ∀ t : Finset (Fin 4), (Graph sharedEdge).IsNClique 3 t → 0 ∈ t → 3 ∈ t →
        t = {0, 1, 3} := by decide
    obtain rfl := hs' s (hT s hs) h0s h2s
    obtain rfl := ht' t (hT t ht) h0t h3t
    obtain ⟨u, -, hu⟩ := hcov 0 1 ((graph_adj _ _ _).mpr (by decide))
    have he : ({0, 1, 2} : Finset (Fin 4)) = {0, 1, 3} :=
      (hu _ ⟨hs, by decide, by decide⟩).trans (hu _ ⟨ht, by decide, by decide⟩).symm
    exact (by decide : ({0, 1, 2} : Finset (Fin 4)) ≠ {0, 1, 3}) he
  simp [edgePartitionIntoTrianglesK4FreeDec, hf]

private theorem rejects_completeFour :
    ¬ edgePartitionIntoTrianglesK4FreeDec (bitEncode completeFour) := by
  let : DecidableRel (Graph completeFour).Adj := fun u v =>
    decidable_of_iff _ (graph_adj completeFour u v).symm
  exact rejects_ill_formed completeFour (fun h => h.2 Finset.univ (by decide))

private def negativeInputs : List (List Bool) :=
  [[true], bitEncode path, bitEncode sharedEdge, bitEncode completeFour,
    bitEncode ((3, [(0, 1), (1, 2), (2, 0), (0, 1)]) : EdgePartitionIntoTrianglesInstance),
    bitEncode ((3, [(0, 1), (1, 2), (2, 0), (1, 0)]) : EdgePartitionIntoTrianglesInstance),
    bitEncode ((3, [(0, 1), (1, 2), (2, 0), (1, 1)]) : EdgePartitionIntoTrianglesInstance),
    bitEncode ((3, [(0, 1), (1, 2), (2, 0), (1, 3)]) : EdgePartitionIntoTrianglesInstance)]

private theorem rejects_negativeInputs (x : List Bool) (hx : x ∈ negativeInputs) :
    ¬ edgePartitionIntoTrianglesK4FreeDec x := by
  simp only [negativeInputs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd : bitDecode (α := EdgePartitionIntoTrianglesInstance) [true] = none := rfl
    simp [edgePartitionIntoTrianglesK4FreeDec, hd]
  · exact rejects_path
  · exact rejects_sharedEdge
  · exact rejects_completeFour
  all_goals
    apply rejects_ill_formed
    intro h
    exact (by unfold EdgePartitionIntoTriangles.WellFormed; decide :
      ¬ EdgePartitionIntoTriangles.WellFormed _) h.1

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime R ∧
    (∃ w, w.length ≤ p.eval (bitEncode triangle).length ∧ R (bitEncode triangle, w)) ∧
    ∀ x ∈ negativeInputs, ∀ w, w.length ≤ p.eval x.length → R (x, w) = false := by
  obtain ⟨p, R, hR, h⟩ := edgePartitionIntoTrianglesK4Free_mem_NP
  refine ⟨p, R, hR, (h _).mp accepts_triangle, fun x hx w hw => ?_⟩
  cases hr : R (x, w)
  · rfl
  · exact (rejects_negativeInputs x hx ((h _).mpr ⟨w, hw, hr⟩)).elim

end CSLibExtTest.Complexity.NPComplete.EdgePartitionIntoTrianglesK4Free
