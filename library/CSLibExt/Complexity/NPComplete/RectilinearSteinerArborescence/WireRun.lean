/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Transport

/-!
# A chain of signed wire steps

Use only the four listed moves and follow every drop of two immediately by `(1, 1)`. Along such
a wire, intermediate output and input charges cancel. A signal realizing the allowed codes
changes phase at every step. A signal reading the prescribed filling on distinct sites and
agreeing at the start realizes all fees and the final phase.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Layout

open Diagram

/-- Permitted displacement and drop pairs for the wire templates. -/
def Moves := [(1, 1), (2, 1), (3, 1), (2, 2)]

/-- Move east by the first component and south by the second. -/
def advance (p : Site) (m : Move) : Site := (p.1 + m.1, p.2 - m.2)

/-- Place a step patch with its base one column east and one horizontal displacement below `p`. -/
def box (p : Site) (m : Move) : Piece :=
  ⟨Patch.step m.1 m.2, ⟨(p.1 + 1, p.2 - m.1), false⟩⟩

/-- For a listed move, use masks marking the top row for a true input or the whole last column
for a false input. -/
def marks (m : Move) (b : Bool) : List ℕ := if b then List.replicate m.1 (2 ^ m.1)
  else List.replicate (m.1 - 1) 0 ++ [2 ^ (m.1 + 1) - 1]

/-- Place the footprint of the selected step masks in the frame of the step at `p`. -/
def ink (p : Site) (m : Move) (b : Bool) : Footprint :=
  (Footprint.ofCols (box p m).patch (marks m b)).place (box p m).frame.atSite

/-- Concatenate the step pieces, placing each at the point reached by the preceding moves. -/
def wire : Site → List Move → List Piece
  | _, [] => []
  | p, m :: ms => box p m :: wire (advance p m) ms

/-- Join the step footprints along the path, complementing the input bit after each move. -/
def fill : Site → List Move → Bool → Footprint
  | _, [], _ => ⟨[], []⟩
  | p, m :: ms, b => (ink p m b).join (fill (advance p m) ms (!b))

/-- The endpoint includes the signal phase. -/
def finish : Site → List Move → Bool → Site × Bool
  | p, [], b => (p, b)
  | p, m :: ms, b => finish (advance p m) ms (!b)

/-- Every move belongs to `Moves`, and each move dropping two is followed immediately by `(1,
1)`. -/
def Follows : List Move → Prop
  | [] => True
  | m :: ms => m ∈ Moves ∧ (m.2 = 2 → ms.head? = some (1, 1)) ∧ Follows ms

variable {p : Site} {m : Move} {ms : List Move} {s : Signal}

/-- For a listed move starting at `p`, the step patch is basic, has sole input `p` and sole
output `advance p m`, and every cell lies strictly east of `p` and at most as far east as the
output. -/
theorem step_facts (p : Site) (hm : m ∈ Moves) :
    (box p m).patch.Basic ∧ (box p m).inputs = [p] ∧ (box p m).outputs = [advance p m] ∧
    (∀ z ∈ (box p m).cells, p.1 < z.1 ∧ z.1 ≤ (advance p m).1) := by
  let g := Patch.step m.1 m.2
  have he : g.Basic ∧ g.inputs = [(-1, (m.1 : ℤ))] ∧
      g.outputs = [((m.1 : ℤ) - 1, (m.1 : ℤ) - m.2)] ∧ g.width = m.1 := by
    unfold g
    simp only [Moves, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    all_goals refine ⟨List.mem_append_right _ (by simp [Patch.steps]), by decide +kernel⟩
  obtain ⟨hb, hi, ho, hw⟩ := he
  refine ⟨hb, ?_, ?_, ?_⟩
  · change g.inputs.map (box p m).frame.atSite = _
    rw [hi, List.map_singleton]
    simp [box, Frame.atSite]
  · change g.outputs.map (box p m).frame.atSite = _
    rw [ho, List.map_singleton]
    congr 1
    apply Prod.ext <;>
      simp only [box, Frame.atSite, Prod.add_def, advance, Bool.false_eq_true, ↓reduceIte] <;> omega
  · intro z hz
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
    change a ∈ g.cells at ha
    have hbound : g.cells.all (fun z => decide (0 ≤ z.1 ∧ z.1 < (m.1 : ℤ))) = true := by
      unfold g
      simp only [Moves, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> decide +kernel
    have := of_decide_eq_true (List.all_eq_true.mp hbound a ha)
    simp only [box, Frame.atSite, Prod.add_def, advance, Bool.false_eq_true, ↓reduceIte]
    omega

private theorem positions (p : Site) (hm : m ∈ Moves) :
    (box p m).frame.atSite (box p m).patch.w = p ∧
    (box p m).frame.atSite (box p m).patch.e = advance p m := by
  have hw : (box p m).inputs = [(box p m).frame.atSite (box p m).patch.w] := by
    have h : (Patch.step m.1 m.2).inputs = [(Patch.step m.1 m.2).w] := by
      simp only [Moves, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> decide +kernel
    exact congrArg (List.map (box p m).frame.atSite) h
  have he : (box p m).outputs = [(box p m).frame.atSite (box p m).patch.e] := by
    have h : (Patch.step m.1 m.2).outputs = [(Patch.step m.1 m.2).e] := by
      simp only [Moves, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> decide +kernel
    exact congrArg (List.map (box p m).frame.atSite) h
  obtain ⟨_, h₁, h₂, _⟩ := step_facts p hm
  exact ⟨(List.cons.inj (hw.symm.trans h₁)).1, (List.cons.inj (he.symm.trans h₂)).1⟩

private theorem step_phase (hm : m ∈ Moves) :
    (box p m).code s = (s p).toNat + 4 * (s (advance p m)).toNat := by
  obtain ⟨hw, he⟩ := positions p hm
  let g := (box p m).patch
  have ht : g.w ∈ g.nodes ∧ g.s ∉ g.nodes ∧ g.e ∈ g.nodes ∧ g.n ∉ g.nodes := by
    change (Patch.step m.1 m.2).w ∈ _ ∧ _
    unfold g
    simp only [box, Moves, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl <;> decide +kernel
  change g.ports (g.active (s ∘ (box p m).frame.atSite)) = _
  rw [g.read, Patch.code]
  simp only [Function.comp_apply]
  change (box p m).frame.atSite g.w = p at hw
  change (box p m).frame.atSite g.e = advance p m at he
  obtain ⟨h₁, h₂, h₃, h₄⟩ := ht
  have h₅ : g.nodes.contains g.s = false := by simp [h₂]
  have h₆ : g.nodes.contains g.n = false := by simp [h₄]
  simp only [List.contains_iff_mem.mpr h₁, List.contains_iff_mem.mpr h₃, h₅, h₆,
    Bool.false_and, Bool.true_and, Bool.toNat_false, Nat.mul_zero, Nat.add_zero, hw, he]

private theorem step_allowed (hm : m ∈ Moves)
    (ha : (box p m).code s ∈ (box p m).patch.codes) : s (advance p m) = !s p := by
  have he : (box p m).patch.codes = [1, 4] := rfl
  rw [step_phase hm, he] at ha
  cases h₁ : s p <;> cases h₂ : s (advance p m) <;> simp [h₁, h₂] at ha ⊢

private theorem step_filled (hm : m ∈ Moves) (b : Bool) (hr : Footprint.Reads s (ink p m b))
    (hb : s p = b) : Filled s [box p m] ∧ s (advance p m) = !b := by
  let k := if b then 1 else 4
  have hk : (k, marks m b) ∈ (box p m).patch.fills := by
    cases b <;> simp [box, Patch.step, marks, k]
  have hn : ¬(box p m).patch.south < (box p m).patch.width := by
    change ¬ (Patch.step m.1 m.2).south < (Patch.step m.1 m.2).width
    simp only [Moves, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> decide +kernel
  have hw : (s ∘ (box p m).frame.atSite) (box p m).patch.w = k.testBit 0 := by
    rw [Function.comp_apply, (positions p hm).1, hb]
    unfold k
    cases b <;> rfl
  obtain ⟨hc, ht, he⟩ := Patch.filled (step_facts p hm).1 hk
    (Footprint.read_place (box p m).frame.inj hr) (fun _ => hw) (fun h => (hn h).elim)
  constructor
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    refine ⟨?_, ht⟩
    intro z hz
    obtain ⟨t, hm', rfl⟩ := List.mem_map.mp hz
    exact hc _ hm'
  · rw [← hb]
    change (box p m).code s = k at he
    apply step_allowed hm
    rw [he]
    exact List.mem_map.mpr ⟨_, hk, rfl⟩

/-- For either initial bit, the sites of the filling are exactly the concatenated cells of the
wire, in order. -/
theorem wire_sites (p : Site) (ms : List Move) (b : Bool) :
    (fill p ms b).sites = (wire p ms).flatMap Piece.cells := by
  induction ms generalizing p b with
  | nil => rfl
  | cons m ms ih =>
    rw [fill, Footprint.join, wire, List.flatMap_cons]
    exact congrArg ((box p m).cells ++ ·) (ih _ _)

/-- Every hole of the wire filling belongs to its list of sites for either initial bit. -/
theorem fill_included (p : Site) (ms : List Move) (b : Bool) : (fill p ms b).Included := by
  induction ms generalizing p b with
  | nil => exact fun _ h => h
  | cons m ms ih =>
    exact Footprint.join_included (List.map_subset _ (List.filter_subset_self _))
      (ih _ _)

/-- If the move list satisfies `Follows`, every step in the wire has a basic patch. -/
theorem wire_legal (p : Site) (h : Follows ms) : Legal (wire p ms) := by
  induction ms generalizing p with
  | nil => simp [wire, Legal]
  | cons m ms ih =>
    rw [Follows] at h
    rw [wire]
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact (step_facts p h.1).1
    · exact ih _ h.2.2 _ hb'

/-- If the moves satisfy `Follows`, then for any test signal and initial phase the wire flux is
the signal's integer value at the start minus its value at the endpoint. -/
theorem wire_flux (p : Site) (b : Bool) (h : Follows ms) (s : Signal) :
    flux s (wire p ms) = ((s p).toNat : ℤ) - (s (finish p ms b).1).toNat := by
  induction ms generalizing p b with
  | nil => simp [wire, finish, flux, pay]
  | cons m ms ih =>
    rw [Follows] at h
    obtain ⟨_, hi, ho, _⟩ := step_facts p h.1
    have he : flux s [box p m] = ((s p).toNat : ℤ) - (s (advance p m)).toNat := by
      simp [flux, pay, hi, ho, Bool.toNat, Bool.cond_eq_ite]
    rw [wire, ← List.singleton_append, flux_append, he, ih _ (!b) h.2.2, finish]
    omega

/-- For moves satisfying `Follows`, if the signal gives every piece an allowed code, the
endpoint carries the phase obtained by toggling the starting value at each move. -/
theorem wire_allowed (h : Follows ms) (ha : Allowed s (wire p ms)) :
    s (finish p ms (s p)).1 = (finish p ms (s p)).2 := by
  induction ms generalizing p with
  | nil => rfl
  | cons m ms ih =>
    rw [Follows] at h
    rw [wire] at ha
    have he := step_allowed h.1 (ha _ List.mem_cons_self)
    rw [finish, ← he]
    exact ih h.2.2 fun a h' => ha _ (List.mem_cons_of_mem _ h')

/-- Suppose the moves satisfy `Follows`, the filling for bit `b` has distinct sites, and the
signal reads it and starts at `b`. Then the signal fills every piece and has the computed phase
at the endpoint. -/
theorem wire_filled (h : Follows ms) (b : Bool) (hr : Footprint.Reads s (fill p ms b))
    (hd : (fill p ms b).sites.Nodup) (hb : s p = b) :
    Filled s (wire p ms) ∧ s (finish p ms b).1 = (finish p ms b).2 := by
  induction ms generalizing p b with
  | nil => exact ⟨by simp [wire, Filled], hb⟩
  | cons m ms ih =>
    rw [Follows] at h
    rw [fill] at hr hd
    obtain ⟨h₁, h₂⟩ := Footprint.read_join hr hd
      (List.map_subset _ (List.filter_subset_self _)) (fill_included _ _ _)
    obtain ⟨he, hp⟩ := step_filled h.1 b h₁ hb
    obtain ⟨ht, ho⟩ := ih h.2.2 _ h₂ (List.nodup_append.mp hd).2.1 hp
    rw [wire, ← List.singleton_append, Filled, List.forall_mem_append]
    exact ⟨⟨he, ht⟩, ho⟩

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Layout
