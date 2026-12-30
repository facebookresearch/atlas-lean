/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Placement
public import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Contact

/-!
# Transport and union of local witnesses

A filling specifies the holes inside its own rectangle, not the state of the adjacent
input sites. Matching the latter separately allows a filling to be used unchanged when
one of the unpriced neighbors is absent.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence

namespace Footprint

/-- Every listed hole belongs to the footprint's site list. -/
def Included (F : Footprint) : Prop := F.holes ⊆ F.sites

/-- On the footprint's sites the signal is true exactly away from its holes. -/
def Reads (s : Signal) (F : Footprint) : Prop := ∀ p ∈ F.sites, s p = true ↔ p ∉ F.holes

variable {F G : Footprint} {s : Signal}

/-- If each footprint contains its holes among its sites, their join does too. -/
theorem join_included (hf : F.Included) (hg : G.Included) : (F.join G).Included := by
  intro p hp
  exact List.mem_append.mpr ((List.mem_append.mp hp).imp (fun h => hf h) (fun h => hg h))

/-- If a signal reads a join with distinct sites and each footprint contains its own holes, it
reads both footprints separately. -/
theorem read_join (h : Reads s (F.join G)) (hd : (F.join G).sites.Nodup)
    (hf : F.Included) (hg : G.Included) : Reads s F ∧ Reads s G := by
  have hdis : F.sites.Disjoint G.sites := List.disjoint_of_nodup_append hd
  constructor
  · intro p hp
    have hnot : p ∉ G.holes := fun h' => hdis hp (hg h')
    simpa only [join, List.mem_append, hnot, or_false] using h p (List.mem_append_left _ hp)
  · intro p hp
    have hnot : p ∉ F.holes := fun h' => hdis (hf h') hp
    simpa only [join, List.mem_append, hnot, false_or] using h p (List.mem_append_right _ hp)

/-- If the coordinate map is injective and the signal reads the placed footprint, its pullback
reads the original footprint. -/
theorem read_place {f : Site → Site} (hi : Function.Injective f) (h : Reads s (F.place f)) :
    Reads (s ∘ f) F := by
  intro p hp
  simpa only [place, List.mem_map_of_injective hi, Function.comp_apply] using
    h _ (List.mem_map_of_mem hp)

end Footprint

namespace Frame

/-- Compose frames by applying `v` first and `u` second, exchanging axes when exactly one frame
does. -/
def comp (u v : Frame) : Frame := ⟨u.atSite v.base, u.vertical ^^ v.vertical⟩

/-- Placement by a frame is injective on lattice sites. -/
theorem inj (u : Frame) : Function.Injective u.atSite := by
  obtain ⟨a, b⟩ := u
  cases b
  · exact add_right_injective a
  · exact (add_right_injective a).comp Prod.swap_injective

private theorem act_comp (u v : Frame) (p : Site) :
    (u.comp v).atSite p = u.atSite (v.atSite p) := by
  obtain ⟨a, i⟩ := u
  obtain ⟨b, j⟩ := v
  cases i <;> cases j <;> simp [comp, atSite, add_assoc]

/-- Compose the piece's frame with an outer frame, keeping its patch. -/
def carry (u : Frame) (b : Piece) : Piece := ⟨b.patch, u.comp b.frame⟩

/-- The cells of a carried piece are its original cells mapped by the outer frame. -/
theorem carry_cells (u : Frame) (b : Piece) : (u.carry b).cells = b.cells.map u.atSite := by
  simp only [carry, Piece.cells, List.map_map, Function.comp_def, funext (act_comp u b.frame)]

/-- The input list of a carried piece is its input list mapped by the outer frame. -/
theorem carry_inputs (u : Frame) (b : Piece) : (u.carry b).inputs = b.inputs.map u.atSite := by
  simp only [carry, Piece.inputs, List.map_map, Function.comp_def, funext (act_comp u b.frame)]

/-- The output list of a carried piece is its output list mapped by the outer frame. -/
theorem carry_outputs (u : Frame) (b : Piece) : (u.carry b).outputs = b.outputs.map u.atSite := by
  simp only [carry, Piece.outputs, List.map_map, Function.comp_def, funext (act_comp u b.frame)]

/-- The forced sites of a carried piece are its forced sites mapped by the outer frame. -/
theorem carry_forced (u : Frame) (b : Piece) : (u.carry b).forced = b.forced.map u.atSite := by
  simp only [carry, Piece.forced, List.map_map, Function.comp_def, funext (act_comp u b.frame)]

/-- A carried piece has the same occupied local nodes as the original piece under the signal
pulled back along the outer frame. -/
theorem carry_local (u : Frame) (b : Piece) (s : Signal) :
    (u.carry b).localSet s = b.localSet (s ∘ u.atSite) := by
  simp only [carry, Piece.localSet, Function.comp_def, act_comp]

end Frame

namespace Patch

variable {g : Patch} {k : ℕ} {cols : List ℕ} {s : Signal}

private theorem unique_fill (h : g.Basic) (hk : (k, cols) ∈ g.fills)
    {other : List ℕ} (ho : (k, other) ∈ g.fills) : cols = other := by
  have hn : g.codes.Nodup := by
    simp only [Basic, squares, steps, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at h
    rcases h with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
    all_goals decide +kernel
  exact congrArg Prod.snd (List.inj_on_of_nodup_map hn hk ho rfl)

private theorem shape (h : g.Basic) :
    g.nodes.Nodup ∧ g.outputs ⊆ g.cells ∧
      (g.w ∈ g.nodes ↔ g.west < g.height) ∧ (g.s ∈ g.nodes ↔ g.south < g.width) ∧
      (g.e ∈ g.nodes ↔ g.east < g.height) ∧ (g.n ∈ g.nodes ↔ g.north < g.width) := by
  simp only [Basic, squares, steps, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at h
  rcases h with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
  all_goals decide +kernel

/-- For a basic patch, the low four bits of the active set's port code are the west, south, east
and north signal values at in-range ports, with false at out-of-range ports. -/
theorem bits (h : g.Basic) :
    let k := g.ports (g.active s)
    (k.testBit 0 = (decide (g.west < g.height) && s g.w)) ∧
    (k.testBit 1 = (decide (g.south < g.width) && s g.s)) ∧
    (k.testBit 2 = (decide (g.east < g.height) && s g.e)) ∧
    (k.testBit 3 = (decide (g.north < g.width) && s g.n)) := by
  obtain ⟨_, _, hw, hs, he, hn⟩ := shape h
  have atPort (z : Site) (p : Prop) [Decidable p] (hz : z ∈ g.nodes ↔ p) :
      g.nodes.contains z = decide p := by
    rw [Bool.eq_iff_iff, List.contains_iff_mem, decide_eq_true_eq, hz]
  have hb : ∀ a b c d : Bool, let k := a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat
    k.testBit 0 = a ∧ k.testBit 1 = b ∧ k.testBit 2 = c ∧ k.testBit 3 = d := by decide +kernel
  simp only [g.read, code, atPort _ _ hw, atPort _ _ hs, atPort _ _ he, atPort _ _ hn]
  exact hb _ _ _ _

/-- On a basic patch, a signal reading a listed filling and matching its active inputs
covers the forced sites, attains the fee and realizes the listed port code. -/
theorem filled (h : g.Basic) (hk : (k, cols) ∈ g.fills)
    (hr : Footprint.Reads s (.ofCols g cols))
    (hw : g.west < g.height → s g.w = k.testBit 0)
    (hs : g.south < g.width → s g.s = k.testBit 1) :
    Covers s g.forced ∧ g.fee = g.charge (g.active s) ∧ g.ports (g.active s) = k := by
  have hcode : k ∈ g.codes := List.mem_map.mpr ⟨_, hk, rfl⟩
  obtain ⟨d, hd, hnode, hforce, hcost, hport, _⟩ := (certified g h).2 _ hcode
  have he := unique_fill h hk hd
  subst d
  obtain ⟨_, _, hW, hS, _, _⟩ := shape h
  have hin (z) (hz : z ∈ g.cells) : s z = true ↔ z ∈ g.decode cols := by
    rw [hr z hz]
    simp only [Footprint.ofCols, decode, List.mem_filter, hz, true_and, Bool.not_eq_true',
      Bool.not_eq_false]
  have hEq : g.active s = (g.filling k cols).toFinset := by
    ext z
    rw [active_iff, List.mem_toFinset]
    constructor
    · rintro ⟨hm, hv⟩
      rw [filling, List.mem_append, List.mem_append]
      rcases List.mem_append.mp hm with hz | hz
      · exact .inl (.inl ((hin z hz).mp hv))
      unfold inputs at hz
      rcases List.mem_append.mp hz with h₁ | h₂
      · split at h₁
        · rename_i h₁'
          have hzw := List.mem_singleton.mp h₁
          subst z
          exact .inl (.inr (by rw [← hw h₁', hv]; exact List.mem_cons_self))
        · contradiction
      · split at h₂
        · rename_i h₂'
          have hzs := List.mem_singleton.mp h₂
          subst z
          exact .inr (by rw [← hs h₂', hv]; exact List.mem_cons_self)
        · contradiction
    · intro hm
      have ha := List.mem_toFinset.mp (hnode (List.mem_toFinset.mpr hm))
      refine ⟨ha, ?_⟩
      rw [filling, List.mem_append, List.mem_append] at hm
      rcases hm with (hc | hw') | hs'
      · exact (hin z (List.mem_filter.mp hc).1).mpr hc
      · split at hw'
        · rename_i he
          have hzw := List.mem_singleton.mp hw'
          subst z
          exact (hw (hW.mp ha)).trans he
        · contradiction
      · split at hs'
        · rename_i he
          have hzs := List.mem_singleton.mp hs'
          subst z
          exact (hs (hS.mp ha)).trans he
        · contradiction
  rw [hEq]
  exact ⟨fun p hp => ((g.active_iff s p).mp (hEq.symm ▸ hforce (List.mem_toFinset.mpr hp))).2,
    hcost.symm, hport⟩

end Patch

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence
