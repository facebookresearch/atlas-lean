/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.EdgePartitionIntoTrianglesDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.EdgePartitionIntoTriangles

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : EdgePartitionIntoTrianglesInstance) :
    edgePartitionIntoTrianglesDec (bitEncode i) = true ↔ WellFormed i ∧
        EdgePartitionIntoTrianglesFeasible i := by
  simp [edgePartitionIntoTrianglesDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : EdgePartitionIntoTrianglesInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2) :=
  SimpleGraph.fromRel_adj _ _ _

/-- The triangle on `0, 1, 2`. -/
private abbrev triangle : EdgePartitionIntoTrianglesInstance := (3, [(0, 1), (1, 2), (0, 2)])

/-- The triangle is covered by the single triangle `{0, 1, 2}`. -/
private theorem triangle_feasible : EdgePartitionIntoTrianglesFeasible triangle := by
  let : DecidableRel (Graph triangle).Adj := fun u v =>
    decidable_of_iff _ (graph_adj triangle u v).symm
  refine ⟨{Finset.univ}, by decide, fun u v _ => ⟨Finset.univ, by simp, fun t ht => ?_⟩⟩
  simpa using ht.1

/-- The path `0 - 1 - 2`. -/
private abbrev path : EdgePartitionIntoTrianglesInstance := (3, [(0, 1), (1, 2)])

/-- A set of triangles covering every edge, no edge by two of them, is an edge partition. -/
private theorem feasible_of_cover (i : EdgePartitionIntoTrianglesInstance) (T : Finset (Finset
    (Fin i.1)))
    (hcl : ∀ t ∈ T, (Graph i).IsNClique 3 t)
    (hex : ∀ u v, (Graph i).Adj u v → ∃ t ∈ T, u ∈ t ∧ v ∈ t)
    (huniq : ∀ u v, (Graph i).Adj u v → ∀ t ∈ T, ∀ t' ∈ T, u ∈ t → v ∈ t → u ∈ t' → v ∈ t' →
      t = t') : EdgePartitionIntoTrianglesFeasible i := by
  refine ⟨T, hcl, fun u v h => ?_⟩
  obtain ⟨t, ht, hu, hv⟩ := hex u v h
  exact ⟨t, ⟨ht, hu, hv⟩, fun t' ⟨ht', hu', hv'⟩ => huniq u v h t' ht' t ht hu' hv' hu hv⟩

set_option synthInstance.maxSize 4096 in
/-- The path has no triangle, so its edge `0 1` lies in no member of any partition. -/
private theorem path_not_feasible : ¬ EdgePartitionIntoTrianglesFeasible path := by
  let : DecidableRel (Graph path).Adj := fun u v => decidable_of_iff _ (graph_adj path u v).symm
  rintro ⟨T, hT, hcov⟩
  obtain ⟨t, ⟨ht, -, -⟩, -⟩ := hcov 0 1 ((graph_adj _ _ _).2 (by decide))
  have none : ∀ t : Finset (Fin 3), ¬ (Graph path).IsNClique 3 t := by decide
  exact none t (hT t ht)

/-- The bowtie: triangles `0 1 2` and `0 3 4` sharing the vertex `0`. -/
private abbrev bowtie : EdgePartitionIntoTrianglesInstance := (5, [(0, 1), (1, 2), (0, 2), (0, 3),
    (3, 4), (0, 4)])

set_option synthInstance.maxSize 4096 in
/-- The bowtie's two triangles cover each of its six edges exactly once: the decision problem
accepts it. -/
example : edgePartitionIntoTrianglesDec (bitEncode bowtie) = true := by
  let : DecidableRel (Graph bowtie).Adj := fun u v => decidable_of_iff _ (graph_adj bowtie u v).symm
  have hw : WellFormed bowtie := by unfold WellFormed; decide
  have hf : EdgePartitionIntoTrianglesFeasible bowtie :=
    feasible_of_cover bowtie {{0, 1, 2}, {0, 3, 4}} (by decide) (by decide) (by decide)
  simp [edgePartitionIntoTrianglesDec, bitDecode_bitEncode, hw, hf]

/-- The single triangle is accepted. -/
example : edgePartitionIntoTrianglesDec (bitEncode triangle) = true := by
  have hw : WellFormed triangle := by unfold WellFormed; decide
  simp [edgePartitionIntoTrianglesDec, bitDecode_bitEncode, hw, triangle_feasible]

/-- The path has no triangle: the decision problem rejects it. -/
example : WellFormed path ∧ edgePartitionIntoTrianglesDec (bitEncode path) = false :=
  ⟨by unfold WellFormed; decide, by simp [edgePartitionIntoTrianglesDec, bitDecode_bitEncode,
      path_not_feasible]⟩

/-- The diamond: `K_4` on `0, 1, 2, 3` without the edge `0 1`. -/
private abbrev diamond : EdgePartitionIntoTrianglesInstance := (4, [(0, 2), (0, 3), (1, 2), (1,
    3), (2, 3)])

set_option synthInstance.maxSize 4096 in
/-- The diamond's edges `0 2` and `1 2` force its two triangles, which both contain the edge
`2 3`: an edge covered twice is not a partition, so the decision problem rejects it. -/
example : WellFormed diamond ∧ edgePartitionIntoTrianglesDec (bitEncode diamond) = false := by
  let : DecidableRel (Graph diamond).Adj := fun u v =>
    decidable_of_iff _ (graph_adj diamond u v).symm
  have hf : ¬ EdgePartitionIntoTrianglesFeasible diamond := by
    rintro ⟨T, hT, hcov⟩
    have only : ∀ t : Finset (Fin 4), (Graph diamond).IsNClique 3 t → 2 ∈ t →
        (0 ∈ t → t = {0, 2, 3}) ∧ (1 ∈ t → t = {1, 2, 3}) := by decide
    obtain ⟨a, ⟨ha, ha0, ha2⟩, -⟩ := hcov 0 2 ((graph_adj _ _ _).2 (by decide))
    obtain ⟨b, ⟨hb, hb1, hb2⟩, -⟩ := hcov 1 2 ((graph_adj _ _ _).2 (by decide))
    have ea := (only a (hT a ha) ha2).1 ha0
    have eb := (only b (hT b hb) hb2).2 hb1
    obtain ⟨c, -, hc⟩ := hcov 2 3 ((graph_adj _ _ _).2 (by decide))
    have h₁ := hc a ⟨ha, by simp [ea], by simp [ea]⟩
    have h₂ := hc b ⟨hb, by simp [eb], by simp [eb]⟩
    rw [ea] at h₁
    rw [eb] at h₂
    exact absurd (h₁.trans h₂.symm) (by decide)
  exact ⟨by unfold WellFormed; decide, by simp [edgePartitionIntoTrianglesDec,
      bitDecode_bitEncode, hf]⟩

/-- A repeated edge is malformed, though its graph is the triangle and is partitioned: the decision
problem rejects it. -/
example : EdgePartitionIntoTrianglesFeasible ((3, [(0, 1), (1, 2), (0, 2), (0,
    1)]) : EdgePartitionIntoTrianglesInstance) ∧
    edgePartitionIntoTrianglesDec (bitEncode ((3, [(0, 1), (1, 2), (0, 2), (0,
        1)]) : EdgePartitionIntoTrianglesInstance)) = false := by
  have hw : ¬ WellFormed ((3, [(0, 1), (1, 2), (0, 2), (0,
      1)]) : EdgePartitionIntoTrianglesInstance) := by
    unfold WellFormed; decide
  have hg : Graph ((3, [(0, 1), (1, 2), (0, 2), (0,
      1)]) : EdgePartitionIntoTrianglesInstance) = Graph triangle := by
    ext u v
    simp only [graph_adj]
    fin_cases u <;> fin_cases v <;> decide
  refine ⟨?_, by simp [edgePartitionIntoTrianglesDec, bitDecode_bitEncode, hw]⟩
  unfold EdgePartitionIntoTrianglesFeasible
  rw [hg]
  exact triangle_feasible

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : edgePartitionIntoTrianglesDec [true] = false := by
  have h : bitDecode (α := EdgePartitionIntoTrianglesInstance) [true] = none := rfl
  simp [edgePartitionIntoTrianglesDec, h]

end MetaMathlibExt.Complexity.NPComplete.EdgePartitionIntoTriangles
