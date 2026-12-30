/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Wires
public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Charges
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Multiset.Bind

/-!
# Coordinates along the wires

Count the coordinates of the subdivided wires in two ways. The path
description visits each wire in order. The bundle description collects
the four vertices of each switch sector, the four vertices of each
optional join, and the interiors of the connecting tracks. Keeping
multiplicities in this count lets us check injectivity by local pieces.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Wires

open Equiv Layout Switch Kind

variable {X E : Type} {τ : Perm X}

namespace Paths

variable [Fintype X] (p : Paths τ)

omit [Fintype X] in
private theorem per_wire (x : X) :
    (∑ i : Fin ((p.mid x).length + 2), ({p.atVertex ⟨x, i⟩} : Multiset Z)) =
      ↑(p.word x) := by
  let f := fun i : Fin ((p.mid x).length + 2) => p.atVertex ⟨x, i⟩
  have he : List.ofFn f = p.word x := by
    apply List.ext_getElem
    · simp [word, Nat.add_assoc]
    · intro i hi hi'
      rw [List.getElem_ofFn]
      rfl
  rw [← he, ← Multiset.sum_map_singleton (↑(List.ofFn f) : Multiset Z),
    Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]
  rfl

/-- For a finite set of contacts, counting every vertex of every path counts the first and
second vertices of all contacts plus all intermediate lists. -/
theorem count :
    (∑ v : p.Vertex, ({p.atVertex v} : Multiset Z)) =
      (∑ x, ({p.first x} : Multiset Z)) + (∑ x, ({p.second x} : Multiset Z)) +
        ∑ x, (↑(p.mid x) : Multiset Z) := by
  have h (x : X) : (↑(p.word x) : Multiset Z) =
      {p.first x} + (↑(p.mid x) + {p.second (τ x)}) := rfl
  rw [Fintype.sum_sigma]
  simp only [p.per_wire, h, Finset.sum_add_distrib]
  rw [Equiv.sum_comp τ (fun x => ({p.second x} : Multiset Z))]
  ac_rfl

end Paths

namespace Bundles

variable (d : Bundles E) (g : Diagram E)

/-- The coordinates contributed by an incidence before joining tracks
into wires, counted with multiplicity. -/
def supply (e : E) : Multiset Z :=
  ↑(d.sector e) + ↑(d.aroundSwitch e) + ↑(d.quad e) + ↑(d.aroundDisk e) +
    ∑ i, (↑(d.rail e i) : Multiset Z)

variable [Fintype E]

private theorem sum_kinds (f : Contact E → Multiset Z) :
    ∑ x, f x = (∑ e, f (main, e)) + (∑ e, f (leaf, e)) +
      (∑ e, f (outgoing, e)) + ∑ e, f (incoming, e) := by
  rw [Fintype.sum_prod_type]
  change ∑ k ∈ ({main, leaf, outgoing, incoming} : Finset Kind), (∑ e, f (k, e)) = _
  simp [add_assoc]

private theorem sum_four (f : E → Fin 4 → Z) :
    (∑ e, (↑[f e 0, f e 1, f e 2, f e 3] : Multiset Z)) =
      (∑ e, ({f e 0} : Multiset Z)) + (∑ e, ({f e 1} : Multiset Z)) +
      (∑ e, ({f e 2} : Multiset Z)) + ∑ e, ({f e 3} : Multiset Z) := by
  simp only [← Finset.sum_add_distrib]
  rfl

omit [Fintype E] in
private theorem sum_tracks (e : E) :
    (∑ i, (↑(d.rail e i) : Multiset Z)) =
    ↑(d.rail e 0) + ↑(d.rail e 1) + ↑(d.rail e 2) +
    ↑(d.rail e 3) + ↑(d.rail e 4) + ↑(d.rail e 5) := by
  simp [Fin.sum_univ_succ]

/-- For a finite set of incidences, each coordinate in the supply appears with the same
multiplicity in the assembled wire paths. -/
theorem count :
    (∑ v : (d.paths g).Vertex, ({(d.paths g).atVertex v} : Multiset Z)) =
      ∑ e, d.supply e := by
  rw [Paths.count, sum_kinds, sum_kinds, sum_kinds]
  simp only [supply, paths, front, rear, cables, sector, quad, sum_tracks, ← Multiset.coe_add,
    Multiset.coe_reverse, Finset.sum_add_distrib, sum_four]
  rw [Equiv.sum_comp g.s (fun e => ({d.join e 0} : Multiset Z)),
    Equiv.sum_comp g.t.symm (fun e => ({d.join e 2} : Multiset Z)),
    Equiv.sum_comp g.s (fun e => ({d.join e 1} : Multiset Z)),
    Equiv.sum_comp g.t.symm (fun e => ({d.join e 3} : Multiset Z)),
    Equiv.sum_comp g.t (fun e => (↑(d.rail e 3) : Multiset Z)),
    Equiv.sum_comp g.s (fun e => (↑(d.rail e 1) : Multiset Z)),
    Equiv.sum_comp g.s (fun e => (↑(d.rail e 0) : Multiset Z))]
  ac_rfl

/-- For a finite set of incidences, a supply with no repetitions gives distinct positions
to all vertices of the subdivided wires. -/
theorem distinct (h : (∑ e, d.supply e).Nodup) : Function.Injective (d.paths g).atVertex := by
  have hn : (Finset.univ.val.map (d.paths g).atVertex).Nodup := by
    rw [← Multiset.sum_map_singleton (Finset.univ.val.map (d.paths g).atVertex), Multiset.map_map]
    rw [← d.count g] at h
    exact h
  exact fun i j he => Multiset.inj_on_of_nodup_map hn i (Finset.mem_univ i)
    j (Finset.mem_univ j) he

end Bundles

namespace Paths

variable (p : Paths τ) (σ : Perm X) (v x y : p.Vertex)

/-- Predecessor along a wire, fixing the first vertex. -/
def retreat (x : p.Vertex) : p.Vertex := ⟨x.1, ⟨x.2.val - 1, by omega⟩⟩

/-- The second vertex of a contact is on the wire from its disk predecessor. -/
def last (i : X) := p.stop (τ.symm i)

/-- For `p.OpenAt v` with `v.2.val < (p.mid v.1).length`, this list
gives the neighbors after cutting between two internal vertices.
Corners list the compulsory neighbor and then the two switch
neighbors in forward and reverse order. Internal vertices list
the successor first when present. -/
noncomputable def incident (v x : p.Vertex) : List p.Vertex := by
  classical
  exact if x.2.val = 0 then [p.advance x, p.last x.1, p.last (σ.symm x.1)]
    else if x.2.val = (p.mid x.1).length + 1 then
      [p.retreat x, p.start (σ (τ x.1)), p.start (τ x.1)]
    else if x = v then [p.retreat x]
    else if p.retreat x = v then [p.advance x]
    else [p.advance x, p.retreat x]

private theorem prev_iff :
    (y.2.val < (p.mid y.1).length + 1 ∧ p.advance y = x) ↔
      0 < x.2.val ∧ p.retreat x = y := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨by simp [advance], congrArg (Sigma.mk y.1) (Fin.ext (by simp [advance]; omega))⟩
  · rintro ⟨h, rfl⟩
    exact ⟨by simp [retreat]; omega,
      congrArg (Sigma.mk x.1) (Fin.ext (by simp [retreat]; omega))⟩

private theorem as_last (i : X) :
    x = p.last i ↔ x.2.val = (p.mid x.1).length + 1 ∧ τ x.1 = i := by
  constructor
  · rintro rfl
    simp [last, stop]
  · rintro ⟨h, rfl⟩
    rw [last, symm_apply_apply]
    exact congrArg (Sigma.mk x.1) (Fin.ext h)

private theorem as_first (i : X) :
    x = p.start i ↔ x.2.val = 0 ∧ x.1 = i := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h, rfl⟩
    exact congrArg (Sigma.mk x.1) (Fin.ext h)

variable {p σ v x y}

private theorem forward (h : p.OpenAt v) :
    (x ≠ v ∧ (p.wiring v h).Edge σ x y) ↔
      (x.2.val < (p.mid x.1).length + 1 ∧ p.advance x = y ∧ x ≠ v) ∨
      (x.2.val = (p.mid x.1).length + 1 ∧
        (y = p.start (τ x.1) ∨ y = p.start (σ (τ x.1)))) := by
  change (_ ∧ ((x ∉ Set.range p.last ∧ p.advance x = y) ∨
    ∃ i, x = p.last i ∧ (y = p.start i ∨ y = p.start (σ i)))) ↔ _
  have hm : x ∉ Set.range p.last ↔ x.2.val < (p.mid x.1).length + 1 := by
    simp only [Set.mem_range, eq_comm (a := p.last _), as_last, exists_and_left,
      exists_eq', and_true]
    omega
  rw [hm]
  simp only [as_last, and_assoc, exists_and_left, exists_eq_left']
  have : x.2.val = (p.mid x.1).length + 1 → x ≠ v := by
    rintro hx rfl
    exact h.right.ne hx
  tauto

private theorem backward (h : p.OpenAt v) :
    (y ≠ v ∧ (p.wiring v h).Edge σ y x) ↔
      (0 < x.2.val ∧ p.retreat x = y ∧ p.retreat x ≠ v) ∨
      (x.2.val = 0 ∧ (y = p.last x.1 ∨ y = p.last (σ.symm x.1))) := by
  rw [forward]
  have he : (y.2.val < (p.mid y.1).length + 1 ∧ p.advance y = x ∧ y ≠ v) ↔
      0 < x.2.val ∧ p.retreat x = y ∧ p.retreat x ≠ v := by
    rw [← and_assoc, p.prev_iff, and_assoc]
    grind
  rw [he]
  simp only [as_first, as_last, Equiv.eq_symm_apply]
  tauto

/-- The neighbor list records the undirected adjacency relation of
the opened wiring when the vertex after the cut is internal. -/
theorem incident_iff (h : p.OpenAt v) (hr : v.2.val < (p.mid v.1).length) :
    y ∈ p.incident σ v x ↔ (p.wiring v h).Adj σ x y := by
  classical
  have h₁ : x.2.val = 0 → x ≠ v := by
    rintro hx rfl
    exact h.left.ne' hx
  have h₂ : x.2.val = (p.mid x.1).length + 1 → p.retreat x ≠ v := by
    rintro hx he
    subst v
    simp only [retreat] at hr
    omega
  change _ ↔ (x ≠ v ∧ (p.wiring v h).Edge σ x y) ∨ (y ≠ v ∧ (p.wiring v h).Edge σ y x)
  rw [forward, backward]
  have h₃ : x.2.val ≠ 0 → p.retreat x ≠ x := by
    intro h' he
    have := congrArg (fun t : p.Vertex => t.2.val) he
    simp only [retreat] at this
    omega
  unfold incident
  split_ifs <;> simp only [List.mem_cons, List.not_mem_nil, or_false] <;> grind

private theorem shift_ne (h : 0 < x.2.val) (h' : x.2.val ≤ (p.mid x.1).length) :
    x ≠ p.advance x ∧ x ≠ p.retreat x ∧ p.advance x ≠ p.retreat x := by
  have he (a b : p.Vertex) (hne : a.2.val ≠ b.2.val) : a ≠ b :=
    fun he => hne (congrArg (fun w : p.Vertex => w.2.val) he)
  exact ⟨he _ _ (by simp [advance]; omega), he _ _ (by simp [retreat]; omega),
    he _ _ (by simp [advance, retreat]; omega)⟩

/-- For a cut at an internal vertex of a subdivided wiring and a
rotation without fixed contacts, every vertex and its listed neighbors
are distinct. -/
theorem incident_nodup (h : p.OpenAt v) (hs : ∀ i, σ i ≠ i) (x : p.Vertex) :
    (x :: p.incident σ v x).Nodup := by
  have hlen : 0 < (p.mid x.1).length := List.length_pos_iff.mpr (h.subdivided x.1)
  unfold incident
  split
  · rename_i he
    have ha : x ≠ p.advance x := by
      intro h'
      have := congrArg (fun w : p.Vertex => w.2.val) h'
      simp [advance, he] at this
    have hl : p.last x.1 ≠ p.last (σ.symm x.1) := by
      intro h'
      have h'' := τ.symm.injective (congrArg Sigma.fst h')
      exact hs x.1 (by rw [h'', apply_symm_apply, ← h''])
    have hb (i : X) : p.advance x ≠ p.last i := by
      simp [as_last, advance, he, hlen.ne']
    have hc (i : X) : x ≠ p.last i := by simp [as_last, he]
    simp [ha, hb, hc, hl]
  split
  · rename_i he
    have ha : x ≠ p.retreat x := by
      intro h'
      have := congrArg (fun w : p.Vertex => w.2.val) h'
      simp [retreat, he] at this
    have hl : p.start (σ (τ x.1)) ≠ p.start (τ x.1) :=
      fun h' => hs _ (congrArg Sigma.fst h')
    have hb (i : X) : p.retreat x ≠ p.start i := by simp [as_first, retreat, he, hlen.ne']
    have hc (i : X) : x ≠ p.start i := by simp [as_first, he]
    simp [ha, hb, hc, hl]
  obtain ⟨h₁, h₂, h₃⟩ := shift_ne (p := p) (x := x) (by omega) (by omega)
  split_ifs <;> simp [h₁, h₂, h₃]

/-- Conditions on the sites assigned to an opened family of paths.
At the specified coordinates the neighbor lists agree up to order.
The geometric bounds must hold and the path indices enumerate the
drawing exactly, with its terminal at the origin after the cut. -/
structure Placed (p : Paths τ) (σ : Perm X) (v : p.Vertex) (d : Drawing) (s : p.Vertex → Site)
    (loc : p.Vertex → Z) : Prop where
  internal : v.2.val < (p.mid v.1).length
  positions : ∀ i, (s i).pos = loc i
  connections : ∀ i, (neighbors (s i)).Perm ((p.incident σ v i).map loc)
  large : 1000 ≤ d.bound
  count : d.rest.length + 1 ≤ d.bound ^ 3
  enumeration : ∃ l : List p.Vertex, l.Nodup ∧ (∀ i, i ∈ l) ∧ l.map s = d.start :: d.rest
  start : s (p.advance v) = d.start
  origin : d.start.pos = (0, 0)
  terminal : d.start.other = .terminal
  bounded : ∀ i, Box ((d.bound : ℤ) / 2) (loc i)
  cone : ∀ i, i ≠ p.advance v → |(loc i).2| < (loc i).1

/-- A placement with distinct coordinates, a cut at an internal vertex
of a subdivided wiring and a rotation without fixed contacts gives a
board for the undirected wiring adjacency. -/
theorem Placed.board {d : Drawing} {s : p.Vertex → Site}
    {loc : p.Vertex → Z} (h : p.Placed σ v d s loc) (hv : p.OpenAt v)
    (hi : Function.Injective loc) (hs : ∀ i, σ i ≠ i) :
    Board d s ((p.wiring v hv).Adj σ) (p.advance v) where
  large := h.large
  count := h.count
  enumeration := h.enumeration
  start := h.start
  origin := h.origin
  terminal := h.terminal
  different := by simpa only [h.positions] using hi
  bounded := by simpa only [h.positions] using h.bounded
  cone := by simpa only [h.positions] using h.cone
  distinct i := by
    rw [h.positions, ((h.connections i).cons _).nodup_iff, ← List.map_cons]
    exact (incident_nodup hv hs i).map hi
  listed i y hy := by
    rw [(h.connections i).mem_iff] at hy
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    exact ⟨j, h.positions j⟩
  edges i j := by
    rw [(h.connections i).mem_iff, h.positions, ← incident_iff hv h.internal]
    simp [hi.eq_iff]
  symmetric _ _ := Or.symm

end Paths

/-- The contact rotation for the expanded diagram has no fixed point. -/
theorem moves (g : Diagram E) (i : Contact E) : Medial.advance g i ≠ i := by
  rcases i with ⟨l, e⟩
  cases l <;> simp [Medial.advance, Diagram.switches, Diagram.route]

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Wires
