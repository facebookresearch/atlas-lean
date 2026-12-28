/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.BFSParents
public import MathlibExt.GraphTheory.PlanarQueueNumber.OuterRoot

/-! # First boundary contacts of breadth-first parent paths -/

namespace PlanarQueueNumber

open SimpleGraph Set

/-- **Walk following a directed relation.** Every step of a walk satisfies a directed relation
(including the empty walk). -/
@[expose] public def Along {V : Type*} {G : SimpleGraph V} (R : V → V → Prop) : ∀ {a b},
    G.Walk a b → Prop
  | _, _, .nil => True
  | a, _, .cons (v := b) _ p => R a b ∧ Along R p

-- If every step lies in a graph $H$, so does the undirected parity chain of the walk.
public theorem chain_le_of_along {V : Type*} {G H : SimpleGraph V} {a b : V} {p : G.Walk a b}
    (h : Along H.Adj p) : Geometry.Faces.walkChain p ≤ H := by
  induction p with
  | nil => exact bot_le
  | cons e p ih =>
    intro x y hxy
    rw [Geometry.Faces.walkChain,symmDiff_def,sup_adj,sdiff_adj,sdiff_adj] at hxy
    rcases hxy with ⟨he,_⟩ | ⟨ht,_⟩
    · rcases (edge_adj .. |>.mp he).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact h.1
      · exact h.1.symm
    · exact ih h.2 ht

namespace BFSParents

open Classical in
/-- **First boundary contact.** First vertex on the parent path lying in $S$, with the root as
fallback. -/
@[expose] public noncomputable def contact {V : Type*} {G : SimpleGraph V} {r : V}
    (T : BFSParents G r)
    (S : Set V) (v : V) : V :=
  if _stop : v ∈ S ∨ v = r then v else contact T S (T.parent v)
termination_by G.dist v r
decreasing_by have hd := T.down v (fun hv => _stop (Or.inr hv)); omega

-- The contact of any vertex in the stopping set is that vertex.
public theorem contact_mem {V : Type*} {G : SimpleGraph V} {r : V} (T : BFSParents G r) {S : Set V}
    {v : V} (hv : v ∈ S) : T.contact S v = v := by rw [contact]; simp [hv]

-- Before reaching the stopping set or the root, a vertex and its parent have the same contact.
public theorem contact_parent {V : Type*} {G : SimpleGraph V} {r : V} (T : BFSParents G r)
    {S : Set V}
    {v : V} (hv : v ∉ S) (hr : v ≠ r) : T.contact S v = T.contact S (T.parent v) := by
  rw [contact]; simp [hv,hr]

/-- **Monochromatic parent forest.** The forest containing exactly the parent-tree edges whose
endpoints have the same label. -/
@[expose] public def monochrome {V D : Type*} {G : SimpleGraph V} {r : V} (T : BFSParents G r)
    (label : V → D) : SimpleGraph V where
  Adj x y := T.tree.Adj x y ∧ label x = label y
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- **Acyclicity after cutting parent edges.** Deleting parent edges that change label leaves an
acyclic graph. -/
public theorem monochrome_acyclic {V D : Type*} [Finite V] {G : SimpleGraph V} {r : V}
    (T : BFSParents G r) (label : V → D) : (T.monochrome label).IsAcyclic :=
  T.tree_isTree.isAcyclic.anti (fun _ _ h => h.1)

end BFSParents

namespace Geometry.Faces

/-- **Ascent to the first boundary contact.** A region vertex has a strictly upward parent path to
its first boundary contact if the root is never an interior vertex of the region. Before contact,
all steps lie in region edges and start off its boundary. All vertices of the prefix have the same
first contact. -/
public theorem first_boundary_contact {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {f : V → ℝ × ℝ} (hgp : GeneralPosition f) (hm : Maximal (fun H => CrossingFree H f) G)
    {r : V} (T : BFSParents G r) (A : Set (Option (Cell G f)))
    (hr : r ∈ (regionGraph A).support → r ∈ (edgeCut A).support) {v : V}
    (hv : v ∈ (regionGraph A).support) :
    let D := (edgeCut A).support
    T.contact D v ∈ D ∧ ∃ Q : G.Walk v (T.contact D v), T.Up Q ∧
      Along (fun u w => u ∉ D ∧ (regionGraph A).Adj u w) Q ∧
      ∀ z ∈ Q.support, T.contact D z = T.contact D v := by
  let finiteV : Fintype V := Fintype.ofFinite V
  let D := (edgeCut A).support
  suffices aux : ∀ n u, G.dist u r = n → u ∈ (regionGraph A).support →
      T.contact D u ∈ D ∧ ∃ Q : G.Walk u (T.contact D u), T.Up Q ∧
        Along (fun z w => z ∉ D ∧ (regionGraph A).Adj z w) Q ∧
        ∀ z ∈ Q.support, T.contact D z = T.contact D u from aux _ v rfl hv
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hlen hu
    by_cases hb : u ∈ D
    · rw [T.contact_mem hb]
      refine ⟨hb,Walk.nil,True.intro,True.intro,?_⟩
      rintro z hz
      rw [Walk.mem_support_nil_iff.mp hz]
      exact T.contact_mem hb
    · have hroot : u ≠ r := fun eq => hb (eq ▸ hr (eq ▸ hu))
      have hd := T.down u hroot
      have step := interior_step hgp hm hu hb (T.step u hroot)
      obtain ⟨hlast,Q,hup,hreg,hlabel⟩ := ih _ (by omega) (T.parent u) rfl step.mem_support_right
      rw [T.contact_parent hb hroot]
      refine ⟨hlast,.cons (T.step u hroot) Q,⟨rfl,hup⟩,⟨⟨hb,step⟩,hreg⟩,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact T.contact_parent hb hroot
      · exact hlabel z hz

/-- **Edges of a first-contact leg.** A first-contact leg belongs to the monochromatic forest for
any labeling of the contacts; its edge chain lies in the region and contains no parent boundary
edge. -/
public theorem contact_leg_edges {V C : Type*} [DecidableEq V] {G : SimpleGraph V} {r : V}
    (T : BFSParents G r) {f : V → ℝ × ℝ} {A : Set (Option (Cell G f))} {a b : V} {Q : G.Walk a b}
    (hup : T.Up Q) (hreg : Along (fun u w => u ∉ (edgeCut A).support ∧ (regionGraph A).Adj u w) Q)
    (label : V → C) (const : ∀ z ∈ Q.support, label z = label a) :
    walkChain Q ≤ T.monochrome label ∧ walkChain Q ≤ regionGraph A \ edgeCut A := by
  suffices h : Along (T.monochrome label).Adj Q ∧ Along (regionGraph A \ edgeCut A).Adj Q from
    ⟨chain_le_of_along h.1,chain_le_of_along h.2⟩
  induction Q with
  | nil => exact ⟨True.intro,True.intro⟩
  | @cons u v w e p ih =>
    obtain ⟨hv,hp⟩ := hup
    obtain ⟨⟨hn,he⟩,ht⟩ := hreg
    have eqc : label v = label u := const v (List.mem_cons_of_mem _ p.start_mem_support)
    have sub := ih hp ht (fun z hz => (const z (List.mem_cons_of_mem _ hz)).trans eqc.symm)
    exact ⟨⟨⟨⟨e.ne,Or.inl hv⟩,eqc.symm⟩,sub.1⟩,
      ⟨(sdiff_adj ..).mpr ⟨he, fun h => hn h.mem_support_left⟩,sub.2⟩⟩

end Geometry.Faces
end PlanarQueueNumber
