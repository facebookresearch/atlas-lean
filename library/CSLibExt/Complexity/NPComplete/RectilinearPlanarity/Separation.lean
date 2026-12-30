/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Scaling
public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.BoxTracks
public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.MeshDisk

/-!
# Disjoint regions for the devices

In a grid drawing of a balanced mesh, the active bends and the open
segments belong to a single link. Each link meets any other only at
a possible shared endpoint. Refinement by three leaves disjoint tubes
for replacing the bends by devices.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

namespace Mesh

/-- Active bend sites and open segments of a positive route. -/
def core (p : Placement) (q : Link → ℤ) (e : Link) : Set (ℤ × ℤ) :=
  {z | (∃ u ∈ (route q e).bends, p u = z) ∨
    ∃ a ∈ (route q e).chain, Between (p a.src) (p a.dst) z a.dir}

/-- Include the two primary endpoints in the route. -/
def rail (p : Placement) (q : Link → ℤ) (e : Link) : Set (ℤ × ℤ) :=
  insert (p (node e.1)) (insert (p (node (tip e))) (core p q e))

/-- The fine sites reserved for a link's device and open leads. -/
def reserve (p : Placement) (q : Link → ℤ) (e : Link) : Set (ℤ × ℤ) :=
  Tube (core p q e) (rail p q e)

variable {m : Mesh} {p : Placement} {q : Link → ℤ} {e d : Link} {a : Dart}

/-- Every site in the open route also belongs to the closed route. -/
theorem core_sub : core p q e ⊆ rail p q e := fun _ h => .inr (.inr h)

private def coarseLabel (u : ℕ) : Label :=
  match (Encodable.decode u : Option ((ℕ × ℕ) ⊕ (Link × Bool))) with
  | some (.inr (e, _)) => post e 0
  | some (.inl v) => baseLabel v
  | none => baseLabel (0,0)

private theorem coarseMark (ha : a ∈ (route q e).chain) :
    LinkMark e s(coarseLabel a.src, coarseLabel a.dst) := by
  have h₁ (v) : coarseLabel (node v) = baseLabel v := by
    simp only [node, coarseLabel, Encodable.encodek]
  have h₂ (b) : coarseLabel (joint e b) = post e 0 := by
    simp only [joint, coarseLabel, Encodable.encodek]
  unfold Course.chain Course.walk at ha
  have h₃ : LinkMark e s(post e 0, baseLabel (tip e)) := by
    rw [Sym2.eq_swap]
    exact .lead _ _
  split_ifs at ha <;> simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false, route] at ha
  · subst a; simp only [h₁]; exact .direct
  · rcases ha with rfl | rfl <;> simp only [h₁, h₂]
    · exact .lead _ _
    · exact h₃
  all_goals
    rcases ha with rfl | rfl | rfl <;> simp only [h₁, h₂]
    · exact .lead _ _
    · exact .localPair _ _
    · exact h₃

namespace Balanced

variable (b : m.Balanced q) (g : Grid (m.vertices q) (darts (m.faces q)) p)

include b in
private theorem reverse_mem (he : e ∈ m.links) (ha : a ∈ (route q e).chain) :
    a.rev ∈ darts (m.faces q) := by
  rw [← b.paired]
  exact Multiset.mem_map.mpr ⟨_, b.segment he ha, rfl⟩

include b g

private theorem no_node (he : e ∈ m.links) {v} (hv : v ∈ m.points) :
    p (node v) ∉ core p q e := by
  rintro (⟨u, hu, h⟩ | ⟨a, ha, hb⟩)
  · have hm : u ∈ m.vertices q := mem_vertices.mpr (.inr ⟨e, he, hu⟩)
    have hq := g.injective (node_mem.mpr hv) hm h.symm
    obtain ⟨_, hw⟩ := route_mem hu
    exact node_ne_joint (hq.trans hw)
  · exact g.clear (b.segment he ha) (b.reverse_mem he ha) (node_mem.mpr hv) hb

private theorem cores (he : e ∈ m.links) (hd : d ∈ m.links) (hne : e ≠ d) :
    Disjoint (core p q e) (core p q d) := by
  have hv {e} (he : e ∈ m.links) {u} (hu : u ∈ (route q e).bends) :
      u ∈ m.vertices q := mem_vertices.mpr (.inr ⟨_, he, hu⟩)
  apply Set.disjoint_left.mpr
  rintro z (⟨u, hu, rfl⟩ | ⟨a, ha, hb⟩) (⟨v, hw, hz⟩ | ⟨r, hr, ht⟩)
  · have heq := g.injective (hv hd hw) (hv he hu) hz
    obtain ⟨_, h₁⟩ := route_mem hu
    obtain ⟨_, h₂⟩ := route_mem hw
    exact hne (joint_eq.mp (h₁.symm.trans (heq.symm.trans h₂))).1
  · exact g.clear (b.segment hd hr) (b.reverse_mem hd hr) (hv he hu) ht
  · rw [← hz] at hb
    exact g.clear (b.segment he ha) (b.reverse_mem he ha) (hv hd hw) hb
  · have hm := coarseMark ha
    rcases g.apart (b.segment he ha) (b.reverse_mem he ha)
      (b.segment hd hr) (b.reverse_mem hd hr) hb ht with rfl | rfl
    · exact hne (hm.unique (coarseMark hr))
    · simp only [Dart.rev] at hm
      rw [Sym2.eq_swap] at hm
      exact hne (hm.unique (coarseMark hr))

private theorem avoid (he : e ∈ m.links) (hd : d ∈ m.links) (hne : e ≠ d) :
    Disjoint (core p q e) (rail p q d) := by
  apply Set.disjoint_left.mpr
  rintro z h (rfl | rfl | ht)
  · exact b.no_node g he (ends hd).1 h
  · exact b.no_node g he (ends hd).2 h
  · exact Set.disjoint_left.mp (b.cores g he hd hne) h ht

/-- In a grid for the balanced mesh no reserved region contains a
scaled primary vertex of the mesh. -/
theorem free (he : e ∈ m.links) {v} (hv : v ∈ m.points) :
    triple (p (node v)) ∉ reserve p q e :=
  fun h => b.no_node g he hv (triple_mem_tube.mp h)

/-- The reserved regions for distinct links of a balanced mesh
are disjoint in any grid for its routes. -/
theorem separate (he : e ∈ m.links) (hd : d ∈ m.links) (hne : e ≠ d) :
    Disjoint (reserve p q e) (reserve p q d) := by
  apply Tube.disjoint core_sub core_sub (b.avoid g he hd hne) (b.avoid g hd he hne.symm)
  have h {e d} (he : e ∈ m.links) (hd : d ∈ m.links) (hne : e ≠ d) {x}
      (hx : x ∈ rail p q e) (hy : x ∈ rail p q d) :
      x = p (node e.1) ∨ x = p (node (tip e)) := by
    rcases hx with h | h | h
    · exact .inl h
    · exact .inr h
    · exact (Set.disjoint_left.mp (b.avoid g he hd hne) h hy).elim
  have eq {v w} (hv : v ∈ m.points) (hw : w ∈ m.points) (heq : p (node v) = p (node w)) :
      baseLabel v = baseLabel w :=
    congrArg baseLabel (node_eq.mp (g.injective (node_mem.mpr hv) (node_mem.mpr hw) heq))
  intro x hx hx' y hy hy'
  by_contra hn
  apply hne
  apply LinkMark.endpoints
  rw [Sym2.eq_iff]
  have h₁ := eq (ends he).1 (ends hd).1
  have h₂ := eq (ends he).1 (ends hd).2
  have h₃ := eq (ends he).2 (ends hd).1
  have h₄ := eq (ends he).2 (ends hd).2
  have := h he hd hne hx hx'
  have := h he hd hne hy hy'
  have := h hd he hne.symm hx' hx
  have := h hd he hne.symm hy' hy
  grind

end Balanced

end Mesh

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
