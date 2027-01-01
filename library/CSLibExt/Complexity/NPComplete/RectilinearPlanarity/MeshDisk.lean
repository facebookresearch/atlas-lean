/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.MeshVertices
public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.IncidenceCount

/-!
# Drawing a balanced mesh

The square boundaries and the perimeter give the complete disk data.
Connectedness and the two distinct southwest and northeast vertices
exclude isolated vertices. The resulting quadrant partition permits
the lattice drawing theorem to be applied to the subdivided links.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

namespace Mesh

variable {m : Mesh} {q : Link → ℤ}

private theorem outgoing (b : m.Balanced q) (v : ℕ) (hv : v ∈ m.vertices q) :
    ∃ e ∈ darts (m.faces q), e.src = v := by
  by_contra! hn
  obtain ⟨k, hk⟩ := b.connected (fun x => decide (x = v)) (by
    intro e he
    have hr : e.rev ∈ darts (m.faces q) := by
      rw [← b.paired]
      exact Multiset.mem_map.mpr ⟨_, he, rfl⟩
    simp [hn _ he, show e.dst ≠ v from hn _ hr])
  have h₀ := hk (node (0,0)) (by simp [node_mem, points])
  have h₁ := hk (node (m.w,m.h)) (by simp [node_mem, points])
  have ht := hk v hv
  simp only [decide_true] at ht
  rw [← ht] at h₀ h₁
  have he := node_eq.mp ((of_decide_eq_true h₀).trans (of_decide_eq_true h₁).symm)
  exact (Nat.ne_of_gt m.wide) (congrArg Prod.fst he.symm)

private theorem outside (b : m.Balanced q) :
    ((m.faces q).map exteriorMark).sum = 1 := by
  have hz : (m.squares.val.map fun p => exteriorMark (cell q p.1 p.2)).sum = 0 := by
    apply Multiset.sum_eq_zero
    intro a ha
    obtain ⟨⟨x, y⟩, h, rfl⟩ := Multiset.mem_map.mp ha
    change (x,y) ∈ m.squares at h
    simp only [squares, Finset.mem_product, Finset.mem_range] at h
    simp [exteriorMark, (b.square h.1 h.2).2]
  simp only [faces, Multiset.map_cons, Multiset.sum_cons, Multiset.map_map,
    Function.comp_def, hz, add_zero]
  simp [exteriorMark, m.perimeter_face.2]

/-- A balanced link assignment with absolute values at most two
defines a disk with one extra vertex per bend. -/
theorem Balanced.disk (b : m.Balanced q) : Disk (m.vertices q) (m.faces q) := by
  have hf : ∀ l ∈ m.faces q, Face l := by
    intro l hl
    rcases Multiset.mem_cons.mp hl with rfl | hj
    · exact m.perimeter_face.1
    obtain ⟨⟨x,y⟩, h, rfl⟩ := Multiset.mem_map.mp hj
    change (x,y) ∈ m.squares at h
    simp only [squares, Finset.mem_product, Finset.mem_range] at h
    exact (b.square h.1 h.2).1
  exact ⟨hf, outside b, b.paired, quadrant_partition hf (outside b) b.paired b.euler (outgoing b),
    b.connected, b.euler⟩

/-- For a balanced assignment there is an integer grid for the prescribed link routes,
including the active bend vertices. -/
theorem Balanced.draw (b : m.Balanced q) :
    ∃ p, Grid (m.vertices q) (darts (m.faces q)) p :=
  b.disk.draw

end Mesh

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
