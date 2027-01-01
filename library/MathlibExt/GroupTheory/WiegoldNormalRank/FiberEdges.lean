/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.FiberFaces

/-!
# Edge pairings on component fibers

Select exactly the edges with both ends in a fiber. A local edge has the same endpoints as the
original one after projection. For component names, every global edge is counted once and the
local face and edge moves still connect the fiber.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon

open Equiv.Perm MetaMathlibExt

variable {D C : Type*} [DecidableEq C] (name : D → C) (c : C)

/-- Select the edges of the fiber, in their original order. -/
@[expose] public def fiberEdges (es : List (Band D)) : List (Band {d // name d = c}) :=
  es.filterMap fun e ↦ if h : name e.val.1 = c ∧ name e.val.2 = c then
    some ⟨(⟨e.val.1, h.1⟩, ⟨e.val.2, h.2⟩), fun eq ↦ e.property (congrArg Subtype.val eq)⟩ else none

private def liftEdge (e : Band {d // name d = c}) : Band D :=
  ⟨(e.val.1.val, e.val.2.val), fun eq ↦ e.property (Subtype.ext eq)⟩

private theorem proj_edges (es : List (Band D)) : (fiberEdges name c es).map (liftEdge name c) =
    es.filter (fun e ↦ decide (name e.val.1 = c ∧ name e.val.2 = c)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases h : name e.val.1 = c ∧ name e.val.2 = c <;>
      simpa [fiberEdges, liftEdge, h] using ih

private theorem getEdge {es : List (Band D)} {e : Band D} (he : e ∈ es)
    (h₁ : name e.val.1 = c) (h₂ : name e.val.2 = c) :
    ∃ t ∈ fiberEdges name c es, liftEdge name c t = e := by
  have h : e ∈ es.filter (fun t ↦ decide (name t.val.1 = c ∧ name t.val.2 = c)) :=
    List.mem_filter.mpr ⟨he, decide_eq_true ⟨h₁, h₂⟩⟩
  rw [← proj_edges name c es] at h
  exact List.mem_map.mp h

private theorem in_global {es : List (Band D)} {e : Band {d // name d = c}}
    (he : e ∈ fiberEdges name c es) : liftEdge name c e ∈ es := by
  have h := List.mem_map_of_mem (f := liftEdge name c) he
  rw [proj_edges] at h
  exact (List.mem_filter.mp h).1

/-- The restricted edges are still a matching. -/
public theorem fiber_separate {es : List (Band D)} (h : Separate es) :
    Separate (fiberEdges name c es) := by
  have sub : ((fiberEdges name c es).map (liftEdge name c)).Sublist es := by
    rw [proj_edges]; exact List.filter_sublist
  refine (List.pairwise_map.mp (h.sublist sub)).imp ?_
  intro a b dis
  apply List.disjoint_left.mpr
  intro z ha hb
  have proj (t : Band {d // name d = c}) (ht : z ∈ ends t) : z.val ∈ ends (liftEdge name c t) := by
    change z.val ∈ (ends t).map Subtype.val; exact List.mem_map_of_mem ht
  exact List.disjoint_left.mp dis (proj _ ha) (proj _ hb)

/-- Every paired dart in the local matching has the same mate as in the original matching. -/
public theorem fiber_pairing [DecidableEq D] {es : List (Band D)} (hd : Separate es)
    (same : ∀ e ∈ es, name e.val.1 = name e.val.2) (z : {d // name d = c}) :
    ((pairing (fiberEdges name c es)) z).val = (pairing es) z.val := by
  by_cases atEdge : ∃ e ∈ es, z.val ∈ ends e
  · obtain ⟨e, he, hz⟩ := atEdge
    obtain ⟨⟨x, y⟩, ne⟩ := e
    change z.val ∈ [x, y] at hz
    have same' := same _ he
    change name x = name y at same'
    have hx : name x = c := (show z.val = x ∨ z.val = y by simpa using hz).elim
      (fun h ↦ h ▸ z.property) (fun h ↦ same'.trans (h ▸ z.property))
    have hy := same'.symm.trans hx
    obtain ⟨t, ht, eq⟩ := getEdge name c he hx hy
    have h₁ := congrArg (fun e : Band D ↦ e.val.1) eq
    have h₂ := congrArg (fun e : Band D ↦ e.val.2) eq
    change t.val.1.val = x at h₁
    change t.val.2.val = y at h₂
    obtain ⟨p₁, p₂⟩ := pairing_pair hd he
    obtain ⟨q₁, q₂⟩ := pairing_pair (fiber_separate name c hd) ht
    rcases (show z.val = x ∨ z.val = y by simpa using hz) with h | h
    · have eq' : z = t.val.1 := Subtype.ext (h.trans h₁.symm)
      rw [h, p₁, eq', q₁]; exact h₂
    · have eq' : z = t.val.2 := Subtype.ext (h.trans h₂.symm)
      rw [h, p₂, eq', q₂]; exact h₁
  · have h (e : Band D) (he : e ∈ es) (hm : z.val ∈ ends e) := atEdge ⟨e, he, hm⟩
    rw [pairing_outside es h, pairing_outside (fiberEdges name c es) ?_]
    intro e he hm
    have mem : z.val ∈ (ends e).map Subtype.val := List.mem_map_of_mem hm
    exact h _ (in_global name c he) mem

/-- Local edge labels are inverse and marks not on an edge retain identity labels. -/
public theorem fiber_labels {G : Type*} [Group G] {es : List (Band D)} (lab : D → G)
    (same : ∀ e ∈ es, name e.val.1 = name e.val.2)
    (hp : ∀ e ∈ es, lab e.val.1 * lab e.val.2 = 1)
    (hg : ∀ d, (∀ e ∈ es, d ∉ ends e) → lab d = 1) :
    (∀ t ∈ fiberEdges name c es, lab t.val.1.val * lab t.val.2.val = 1) ∧
      ∀ z : {d // name d = c}, (∀ t ∈ fiberEdges name c es, z ∉ ends t) → lab z.val = 1 := by
  refine ⟨fun t ht ↦ hp _ (in_global name c ht), fun z none ↦ hg _ ?_⟩
  intro e he hz
  simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at hz
  have hx : name e.val.1 = c := hz.elim (fun h ↦ h ▸ z.property)
    (fun h ↦ (same e he).trans (h ▸ z.property))
  obtain ⟨t, ht, rfl⟩ := getEdge name c he hx ((same e he).symm.trans hx)
  exact none t ht (hz.elim (fun h ↦ (Subtype.ext h : z = t.val.1) ▸ List.mem_cons_self)
    (fun h ↦ (Subtype.ext h : z = t.val.2) ▸ (by simp [ends])))

/-- If equal names are precisely connected components, the restricted moves still connect
each fiber. A path between points of a component never needs darts outside that component. -/
public theorem fiber_connected [DecidableEq D] (p : Equiv.Perm D) (es : List (Band D))
    (hp : ∀ d, name (p d) = name d) (he : ∀ e ∈ es, name e.val.1 = name e.val.2)
    (hc : ∀ a b, name a = name b → (sew (disks p) es).cc a b) :
    let pp := p.subtypePerm (p := (name · = c)) (fun d ↦ (hp d).congr_left)
    (sew (disks pp) (fiberEdges name c es)).cc = ⊤ := by
  intro pp
  let C := (sew (disks pp) (fiberEdges name c es)).cc
  let read (d : D) : Option (Quotient C) :=
    if h : name d = c then some (Quotient.mk C ⟨d, h⟩) else none
  have atD (d : {z // name z = c}) : read d.val = some (Quotient.mk C d) := by
    simp [read, d.property]
  obtain ⟨next, edge⟩ := (sew_cc_le (S := disks pp) (es := fiberEdges name c es)).mp le_rfl
  have le : (sew (disks p) es).cc ≤ Setoid.ker read := by
    apply sew_cc_le.mpr
    refine ⟨sameCycle_setoid_le_iff.mpr (fun d ↦ ?_), fun e hm ↦ ?_⟩
    · by_cases h : name d = c
      · let z : {z // name z = c} := ⟨d, h⟩
        change read z.val = read (pp z).val
        rw [atD, atD]
        exact congrArg some (Quotient.sound (next (SameCycle.refl pp z).apply_right))
      · change read d = read (p d)
        simp [read, hp, h]
    · by_cases h : name e.val.1 = c
      · obtain ⟨t, ht, rfl⟩ := getEdge name c hm h ((he e hm).symm.trans h)
        change read t.val.1.val = read t.val.2.val
        rw [atD, atD]; exact congrArg some (Quotient.sound (edge t ht))
      · change read e.val.1 = read e.val.2
        simp [read, h, ← he e hm]
  apply Setoid.eq_top_iff.mpr
  intro x y
  have hxy : read x.val = read y.val := le (hc _ _ (x.property.trans y.property.symm))
  rw [atD, atD] at hxy
  exact Quotient.exact (Option.some.inj hxy)

/-- Sum of the local edge counts of an edge-invariant partition. -/
public theorem sum_fiber_edges [Fintype C] (es : List (Band D))
    (h : ∀ e ∈ es, name e.val.1 = name e.val.2) :
    ∑ t, (fiberEdges name t es).length = es.length := by
  induction es with
  | nil => simp [fiberEdges]
  | cons e es ih =>
    have len (t : C) : (fiberEdges name t (e :: es)).length =
        (if name e.val.1 = t then 1 else 0) + (fiberEdges name t es).length := by
      by_cases he : name e.val.1 = t
      · simp [fiberEdges, he, (h _ List.mem_cons_self).symm.trans he, Nat.add_comm]
      · simp [fiberEdges, he]
    simp only [len, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      List.length_cons, ih (fun a ha ↦ h a (List.mem_cons_of_mem _ ha))]
    omega

end MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon
