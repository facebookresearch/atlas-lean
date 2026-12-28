/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.SplitInterfaces

/-! # Boundaries and separator vertices of first-contact children -/

namespace PlanarQueueNumber.Geometry.Faces

open SimpleGraph Set List

/-- **Incidence of child boundaries and legs.** Every child is either bounded by its simple walk
or empty, and every nonempty open leg occurs in the boundary of at least one nondegenerate child.
-/
public theorem child_interfaces {V : Type} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {f : V → ℝ × ℝ}
    (gp : GeneralPosition f) (hs : Separated G f) {r : V} {T : BFSParents G r} {A : Set (Option
      (Cell G f))}
    {old : V → V} (F : ContactFrame T A old)
    (Q : ∀ i, G.Walk (F.t i) (T.contact (edgeCut A).support (F.t i)))
    (up : ∀ i, T.Up (Q i)) (inside : ∀ i, Along (fun u v => u ∉ (edgeCut A).support ∧
      (regionGraph A).Adj u v) (Q i))
    (same : ∀ i z, z ∈ (Q i).support → T.contact (edgeCut A).support z = T.contact
      (edgeCut A).support (F.t i))
    (B : Fin 3 → Set (Option (Cell G f))) (hB : ∀ i, none ∉ B i ∧ edgeCut (B i) = walkChain
      (childWalk F.P Q (tripodSideAdj F.face) i))
    {J : Set V} (hj : J = (edgeCut A).support ∪ {x | ∃ i, x ∈ (Q i).support.dropLast}) :
    (∀ i, (childWalk F.P Q (tripodSideAdj F.face) i).IsCycle ∨ B i = ∅) ∧
    (∀ i, (edgeCut (B i)).support ⊆ J) ∧
    (∀ x ∈ J, x ∈ (edgeCut A).support ∨ ∃ i, x ∈ (edgeCut (B i)).support) ∧ ((cellOf F.face).val :
      Set V) ⊆ J := by
  let finiteV : Fintype V := Fintype.ofFinite V
  let s i := T.contact (edgeCut A).support (F.t i)
  let W i := childWalk F.P Q (tripodSideAdj F.face) i
  have inj : Function.Injective s := fun i j eq => (F.rainbow i).symm.trans
    ((congrArg F.label eq).trans (F.rainbow j))
  have off {a b} (p : G.Walk a b) (h : Along (fun u v => u ∉ (edgeCut A).support ∧
    (regionGraph A).Adj u v) p) :
      Along (fun u _ => u ∉ (edgeCut A).support) p := by
    induction p with
    | nil => trivial
    | cons _ _ ih => exact ⟨h.1.1,ih h.2⟩
  have paint i z (hz : z ∈ (Q i).support) := (congrArg F.label (same _ _ hz)).trans (F.rainbow i)
  have openPath (i : Fin 3) : (W i).dropLast.IsPath := contact_child_open_path T inj F.P Q _ F.cycle
    F.cut up
    (fun j => off _ (inside j)) _ paint i
  have alt (i : Fin 3) : (W i).IsCycle ∨ B i = ∅ := by
    rcases contact_child_cycle_or_zero T inj F.P Q _ F.cycle F.cut up (fun j => off _
      (inside j)) _ paint i with h | h
    · exact Or.inl h
    · exact Or.inr (empty_cut_region gp hs (hB i).1 ((hB i).2.trans h)).1
  have on (i x) (hx : x ∈ (F.P i).support) : x ∈ (edgeCut A).support := by
    obtain ⟨a,b,eq⟩ := F.slice i
    rw [eq,List.mem_append] at hx
    exact hx.elim (fun h => F.boundary _ _ ((List.drop_suffix ..).subset h)) (fun h => F.boundary _
      _ ((List.take_prefix ..).subset h))
  have boundary (i) (cy : (W i).IsCycle) (x) : x ∈ (edgeCut (B i)).support ↔
      x ∈ (Q i).support.dropLast ∨ x ∈ (F.P i).support ∨ x ∈ (Q (i+1)).support.dropLast := by
    rw [(hB i).2,walkChain_of_trail cy.isTrail,support_cycle_word cy,child_boundary_word]
    simp only [List.mem_append,List.mem_reverse]
  have leg (i x) (hx : x ∈ (Q i).support.dropLast) : x ∈ (edgeCut (B i)).support := by
    have hq : 0 < (Q i).length := by
      by_contra! hz
      have hn : (Q i).Nil := Walk.length_eq_zero_iff.mp (by omega)
      simp [Walk.nil_iff_support_eq.mp hn] at hx
    have hp : 0 < (F.P i).length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne (inj.ne
      (by fin_cases i <;> decide)))
    have hlen : 3 ≤ (W i).length := by
      simp only [W,childWalk,Walk.length_append,Walk.length_concat,Walk.length_reverse]
      omega
    have cy := Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr ⟨openPath i,hlen⟩
    exact (boundary _ cy _).mpr (Or.inl hx)
  refine ⟨alt,?_,?_,?_⟩
  · intro i x hx
    rw [hj]
    rcases alt i with cy | empty
    · rcases (boundary _ cy _).mp hx with h | h | h
      · exact Or.inr ⟨_,h⟩
      · exact Or.inl (on _ _ h)
      · exact Or.inr ⟨_,h⟩
    · obtain ⟨z,hz⟩ := hx; simp [empty,edgeCut] at hz
  · intro x hx; rw [hj] at hx
    exact hx.imp_right (fun ⟨i,h⟩ => ⟨i,leg i x h⟩)
  · intro x hx
    have corn (i) : F.t i ∈ J := by
      rw [hj]
      have he := (Q i).dropLast_support_concat
      have h := (Q i).start_mem_support
      rw [← he,List.mem_append,List.mem_singleton] at h
      exact h.elim (fun hn => Or.inr ⟨i,hn⟩) (fun he => Or.inl (he ▸ on i _
        (F.P i).start_mem_support))
    rcases (show x = F.t 0 ∨ x = F.t 1 ∨ x = F.t 2 by simpa [cellOf] using hx) with h | h | h
    all_goals exact h ▸ corn _

end PlanarQueueNumber.Geometry.Faces
