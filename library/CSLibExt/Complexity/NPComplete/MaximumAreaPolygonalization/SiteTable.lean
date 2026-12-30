/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Walk
public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.BundleGraph

/-!
# Counting sites from translated path descriptions

Each wire contributes all its vertices except for the one moved
to the origin. Neighbors are translated with the site, with one
exception at the attachment to the external terminal.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Wires.Paths

open Layout Layout.Streets Equiv

variable {X : Type} {τ σ : Perm X} {p : Paths τ} {v : p.Vertex}

private theorem place_record (w z : Z) (l : List Z)
    (hn : z ∉ l) (hl : 1 ≤ l.length ∧ l.length ≤ 3) :
    place w (record z l) = record (w + z) (l.map (w + ·)) := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩ <;>
    simp_all [record, place, eq_comm (b := z)]
  omega

private theorem place_hook (w z : Z) (l : List Z) (x y : Z)
    (hl : l.map (w + ·) = [x, y]) :
    place w {record z l with wire := z} = record (w + z) [x,(0,0)] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp_all [record, place]

/-- All sites contributed by a vertex, omitting the external root. -/
def batch (σ : Perm X) (v x : p.Vertex) : Multiset Site := by
  classical
  exact if x = p.advance v then 0 else {site σ v x}

private theorem row_site (h : Opening v) (hs : ∀ i, σ i ≠ i)
    (hi : Function.Injective p.atVertex) (x : p.Vertex) (w z : Z) (l : List Z) (cut : Bool)
    (hc : cut ↔ x.1 = v.1) (hz : w + z = p.atVertex x)
    (hn : l.map (w + ·) = (p.incident σ v x).map p.atVertex) :
    (↑((row cut x.2 z l).map (place w)) : Multiset Site) = batch σ v x := by
  classical
  have hr : x = p.advance v ↔ cut ∧ x.2.val = 2 := by
    rw [vertex_eq, hc, h.root_index]
    rfl
  have he : x = exit v ↔ cut ∧ x.2.val = 3 := by
    rw [vertex_eq, hc, h.exit_index]
    rfl
  unfold row batch
  by_cases hx : x = p.advance v
  · simp [hx, hr.mp hx]
  rw [ite_eq_right (mt hr.mpr hx), ite_eq_right hx]
  have hpos : coord v x = p.atVertex x := ite_eq_right hx
  by_cases hy : x = exit v
  · simp only [ite_eq_left (he.mp hy), List.map_singleton, Multiset.coe_singleton, site, hpos]
    subst x
    rw [h.exit_incident] at hn ⊢
    have ht : p.advance (exit v) ≠ p.advance v := by
      intro heq
      have hv := congrArg (fun t : p.Vertex => t.2.val) heq
      rw [h.root_index] at hv
      change min ((exit v).2.val + 1) ((p.mid v.1).length + 1) = 2 at hv
      rw [h.exit_index] at hv
      have := h.room
      omega
    rw [place_hook w z l _ _ hn, hz]
    simp [coord, ht]
  simp only [ite_eq_right (mt he.mpr hy), List.map_singleton, Multiset.coe_singleton, site, hpos]
  have hu : z ∉ l := by
    intro hl
    have hm := List.mem_map_of_mem (f := (w + ·)) hl
    rw [hn, hz] at hm
    exact (List.nodup_cons.mp ((incident_nodup h.toOpenAt hs x).map hi)).1 hm
  have hl : 1 ≤ l.length ∧ l.length ≤ 3 := by
    have heq : l.length = (p.incident σ v x).length := by
      simpa using congrArg List.length hn
    rw [heq]
    unfold incident
    split_ifs <;> simp
  have hm : (p.incident σ v x).map (coord v) = (p.incident σ v x).map p.atVertex := by
    apply List.map_congr_left
    intro y hy'
    exact ite_eq_right (by rintro rfl; exact hy ((h.root_mem σ x).mp hy'))
  rw [place_record w z l hu hl, hz, hn, hm]

/-- For a valid opening with distinct raw positions and no fixed
contacts, a wire description translating to the given tape with the
correct cut flag supplies exactly that wire's batches of sites. -/
theorem rows_eq (h : Opening v) (hs : ∀ i, σ i ≠ i)
    (hi : Function.Injective p.atVertex) (i : X) (w : Z) (t : Tape) (cut : Bool)
    (hc : cut ↔ i = v.1) (ht : p.tape σ i = t.move w) :
    (↑((rows cut t).map (place w)) : Multiset Site) =
      ∑ j : Fin ((p.mid i).length + 2), batch σ v ⟨i,j⟩ := by
  have hl : t.size = (p.mid i).length := by
    rw [← Tape.move_size w, ← ht]
    rfl
  rw [rows, List.map_flatMap, flat_sum _ (List.nodup_finRange _),
    show (List.finRange (t.size + 2)).toFinset = Finset.univ by ext; simp]
  apply Fintype.sum_equiv (finCongr (congrArg (· + 2) hl))
  intro j
  refine row_site h hs hi ⟨i, finCongr (congrArg (· + 2) hl) j⟩ w (t.point j)
    (t.near cut j) cut hc ?_ ?_
  · rw [← Tape.move_point, ← ht]
    exact p.tape_point σ ⟨i, finCongr (congrArg (· + 2) hl) j⟩
  · rw [← Tape.move_near, ← ht]
    exact tape_near h σ ⟨i, finCongr (congrArg (· + 2) hl) j⟩ cut hc

/-- For a finite family of paths, suppose the external root is the
start site and the remaining sites count the vertex batches. Then
the drawing lists all vertices without repeats. -/
theorem enumeration [Fintype X] {d : Drawing} (h : site σ (p := p) v (p.advance v) = d.start)
    (he : (↑d.rest : Multiset Site) = ∑ x, batch σ v x) :
    ∃ l : List p.Vertex, l.Nodup ∧ (∀ x, x ∈ l) ∧ l.map (site σ v) = d.start :: d.rest := by
  classical
  let l := (Finset.univ : Finset p.Vertex).toList
  have hs (x : p.Vertex) : ({site σ v x} : Multiset Site) =
      (if x = p.advance v then {d.start} else 0) + batch σ v x := by
    by_cases hx : x = p.advance v <;> simp [batch, hx, h]
  have hl : (↑(l.map (site σ v)) : Multiset Site) = ∑ x, ({site σ v x} : Multiset Site) := by
    rw [← Multiset.sum_map_singleton (↑(l.map (site σ v)) : Multiset Site),
      Multiset.map_coe, Multiset.sum_coe, List.map_map]
    simp [l]
  have hp : (d.start :: d.rest).Perm (l.map (site σ v)) := by
    apply Multiset.coe_eq_coe.mp
    rw [hl]
    simp only [hs, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ← he]
    rfl
  have hrel : Relation.Comp (· = List.map (site σ v) ·) List.Perm (d.start :: d.rest) l := by
    rw [List.eq_map_comp_perm]
    exact hp
  obtain ⟨l', h₁, h₂⟩ := hrel
  exact ⟨l', h₂.nodup_iff.mpr (Finset.nodup_toList _),
    fun x => h₂.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ x)), h₁.symm⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Wires.Paths
