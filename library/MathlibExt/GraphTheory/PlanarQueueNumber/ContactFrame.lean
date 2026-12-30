/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.InheritedLabels

/-! # Selecting a rainbow face and slicing the parent at its three ancestor contacts -/

namespace PlanarQueueNumber.Geometry.Faces

open SimpleGraph Set List

/-- **First-contact frame.** Boundary data for a recursive split. Each marked arc runs from one
contact to the next, using exactly a suffix of one color block and a prefix of the following
block. -/
public structure ContactFrame {V : Type} [DecidableEq V] {G : SimpleGraph V} {f : V → ℝ × ℝ} {r : V}
    (T : BFSParents G r) (A : Set (Option (Cell G f))) (old : V → V) where
  /-- **Corners.** Corners of the selected triangular face in positive cyclic order. -/
  t : Fin 3 → V
  /-- **Empty face.** The central triangle is empty. -/
  face : EmptyTri f G (t 0) (t 1) (t 2)
  /-- **Face membership.** The selected face lies in the parent. -/
  selected : some (cellOf face) ∈ A
  /-- **Boundary blocks.** Boundary blocks in the orientation of the central face. -/
  R : Fin 3 → List V
  /-- **Inherited pieces.** Each block has at most two inherited labels in contiguous pieces. -/
  packed : ∀ i, Packed (ConstantOnWord old) 2 (R i)
  /-- **Boundary membership.** All vertices of all three blocks lie on the parent boundary. -/
  boundary : ∀ i x, x ∈ R i → x ∈ (edgeCut A).support
  /-- **Boundary coloring.** The three-block coloring of boundary vertices. -/
  label : V → Fin 3
  /-- **Colors at first contact.** Each first contact has the color of its corner. -/
  rainbow : ∀ i, label (T.contact (edgeCut A).support (t i)) = i
  /-- **Contact walks.** The three walks between contacts, in cyclic order. -/
  P : ∀ i : Fin 3, G.Walk (T.contact (edgeCut A).support (t i)) (T.contact (edgeCut A).support (t
    (i+1)))
  /-- **Simple boundary cycle.** The three walks concatenate to a cycle. -/
  cycle : (parentWalk P).IsCycle
  /-- **Parent cut.** This cycle bounds the parent face set. -/
  cut : edgeCut A = (parentWalk P).toSubgraph.spanningCoe
  /-- **Endpoints of the arcs.** The suffix and prefix defining each walk include their contacts.
  -/
  slice : ∀ i, ∃ x y, (P i).support = (R i).drop x ++ (R (i+1)).take y
  /-- **Colors along an arc.** Each contact walk uses only the two corresponding colors. -/
  colors : ∀ i v, v ∈ (P i).support → label (T.contact (edgeCut A).support v) = i ∨
    label (T.contact (edgeCut A).support v) = i+1

/-- **First contacts in a filled cycle.** Consider a finite, maximal crossing-free drawing in
general position. Suppose a simple cycle bounds a region excluding the exterior, the breadth-first
root is not interior to that region, and the inherited labels are constant on at most six
successive pieces covering the boundary cycle. There is a tricolored face with a first contact in
each of three boundary blocks; the blocks may be read in either orientation. -/
public theorem exists_contact_frame {V : Type} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {f : V → ℝ × ℝ} (gp : GeneralPosition f) (hm : Maximal (fun K => CrossingFree K f) G)
    {r u : V} (T : BFSParents G r) {A : Set (Option (Cell G f))} (ha : none ∉ A)
    (root : r ∈ (regionGraph A).support → r ∈ (edgeCut A).support) {p : G.Walk u u}
    (hp : p.IsCycle) (hb : edgeCut A = p.toSubgraph.spanningCoe) {old : V → V}
    (hw : Packed (ConstantOnWord old) 6 p.support.dropLast) : Nonempty (ContactFrame T A old) := by
  classical
  let finiteV : Fintype V := Fintype.ofFinite V
  let D := (edgeCut A).support
  have supp (z : V) : z ∈ D ↔ z ∈ p.support.dropLast := by
    dsimp [D]
    rw [hb]
    exact support_cycle_word (x := z) hp
  have rep := hb.symm ▸ represents_walk p hp
  obtain ⟨R,eq,hR⟩ := three_arcs_of_six (fun a b l (h : ConstantOnWord old (a::b::l)) =>
    ⟨fun x hx y hy => by simp only [List.mem_singleton] at hx hy; rw [hx,hy],h.sub
      (fun _ hz => List.mem_cons_of_mem _ hz)⟩) hw (rep.2.1)
  rw [eq] at rep
  obtain ⟨base,hcolor⟩ := boundary_colors R rep.1
  have on (i z) (hz : z ∈ R i) : z ∈ D := by
    rw [supp,eq]; fin_cases i <;> simp only [List.mem_append] <;> tauto
  let paint z := base (T.contact D z)
  have bcol (i z) (hz : z ∈ R i) : paint z = i := by
    rw [show paint z = base (T.contact D z) from rfl,T.contact_mem (on i z hz)]
    exact hcolor i z hz
  have door := unique_boundary_door rep (fun i => (hR i).1) paint bcol
  have hs := separated_of_free gp.1 hm.prop
  obtain ⟨a,b,c,h,ht,hrain⟩ := rainbow_in_filling hs gp ha paint door
  let t : Fin 3 → V := ![a,b,c]
  let π i := paint (t i)
  have inj : Function.Injective π := by
    obtain ⟨hab,hac,hbc⟩ := hrain
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [π,t,Fin.isValue]
  let e := Equiv.ofBijective π ((Finite.injective_iff_bijective).mp inj)
  let s i := T.contact D (t i)
  have sh (i) : s i ∈ D := (first_boundary_contact gp hm T A root (selected_corner (t :=
    t) gp hs h ht i)).1
  have mem (i) : s i ∈ R (π i) := by
    have hh := (supp _).mp (sh i); rw [eq] at hh
    have hπ : base (s i) = π i := rfl
    rcases (show s i ∈ R 0 ∨ s i ∈ R 1 ∨ s i ∈ R 2 by simpa [List.mem_append,or_assoc] using
      hh) with h | h | h
    all_goals exact (hπ.symm.trans (hcolor _ _ h)) ▸ h
  obtain ⟨rev,hrep⟩ := orient_arcs R rep π inj
  let B i := if rev then (R (π i)).reverse else R (π i)
  have mb (i z) : z ∈ B i ↔ z ∈ R (π i) := by cases rev <;> simp [B]
  obtain ⟨P,cy,hb',slice⟩ := contact_walks B hrep (fun _ _ h => h.1) s (fun i => (mb _ _).mpr
    (mem i))
  let label z := e.symm (base z)
  have colors (i z) (hz : z ∈ B i) : label (T.contact D z) = i := by
    change e.symm (paint z) = i
    exact e.symm_apply_eq.mpr (bcol _ _ ((mb _ _).mp hz))
  refine ⟨⟨t,h,ht,B,?_,fun i z hz => on _ z ((mb _ _).mp hz),label,fun i => e.symm_apply_apply i,
    P,cy,hb',slice,?_⟩⟩
  · intro i; cases rev
    · exact (hR _).2
    · exact packed_reverse_labels (hR _).2
  · intro i z hz
    obtain ⟨x,y,he⟩ := slice i
    rw [he,List.mem_append] at hz
    exact hz.imp (fun h => colors _ _ ((List.drop_suffix ..).subset h)) (fun h => colors _ _
      ((List.take_prefix ..).subset h))

end PlanarQueueNumber.Geometry.Faces
