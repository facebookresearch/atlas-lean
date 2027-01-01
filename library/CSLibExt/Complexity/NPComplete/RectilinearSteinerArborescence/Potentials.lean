/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Wires
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Perm.Basic

/-!
# Addition of local charges

For a balanced list of basic pieces, input and output charges cancel, so the sum of charges is
twice the number of occupied cell occurrences. If a supported signal covers all forced sites and
that doubled count is within the sum of the fees, every piece attains its fee and has a listed
port code.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence

/-- A Boolean occupancy value at each lattice site. -/
abbrev Signal := Site → Bool

/-- Each occupied site has an occupied neighbor to its left or immediately below it. -/
def Supported (s : Signal) : Prop := ∀ z, s z → s (left z) ∨ s (below z)

/-- The signal marks every listed site as occupied. -/
def Covers (s : Signal) (L : List Site) : Prop := ∀ z ∈ L, s z

/-- Count occupied entries of the site list, including repeated occurrences. -/
abbrev pay (s : Signal) (L : List Site) : ℕ := L.countP s

/-- The occupied count of a concatenation is the sum of the two counts. -/
@[simp] theorem pay_append (s : Signal) (L R : List Site) :
    pay s (L ++ R) = pay s L + pay s R := List.countP_append

/-- A lattice translation together with a flag for exchanging the axes before translation. -/
structure Frame where
  base : Site
  vertical : Bool

/-- Exchange the coordinates when the frame is vertical, then add its base point. -/
def Frame.atSite (t : Frame) (p : Site) : Site :=
  t.base + if t.vertical then p.swap else p

private theorem Frame.pull {s : Signal} (t : Frame) (hs : Supported s) :
    Supported (s ∘ t.atSite) := by
  intro z hz
  have h := hs _ hz
  obtain ⟨p, b⟩ := t
  cases b
  · simpa only [Function.comp_apply, atSite, Prod.add_def, Bool.false_eq_true, ↓reduceIte,
      left, below, ← sub_eq_add_neg, ← add_sub_assoc] using h
  · simpa only [Function.comp_apply, atSite, Prod.add_def, Prod.swap, ↓reduceIte,
      left, below, ← add_sub_assoc] using h.symm

/-- A patch and the frame placing it on the lattice. -/
structure Piece where
  patch : Patch
  frame : Frame

namespace Patch

/-- The patch belongs to the list of square or wire templates. -/
abbrev Basic (g : Patch) : Prop := g ∈ squares ++ steps

/-- The finite set of patch nodes marked by the signal. -/
def active (g : Patch) (s : Signal) : Finset Site := (g.nodes.filter s).toFinset

/-- A site belongs to the active set precisely when it is a patch node marked by the signal. -/
theorem active_iff (g : Patch) (s : Signal) (p : Site) :
    p ∈ g.active s ↔ p ∈ g.nodes ∧ s p := by simp only [active, List.mem_toFinset, List.mem_filter]

private theorem bookkeeping (g : Patch) (h : g.Basic) :
    g.nodes.Nodup ∧ g.forced ⊆ g.cells ∧
    ((g.nodes.flatMap fun p => List.replicate (g.weight p) p) ++ g.outputs).Perm
      (g.cells ++ g.cells ++ g.inputs) := by
  simp only [Basic, squares, steps, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at h
  rcases h with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
  all_goals refine ⟨by decide +kernel, fun _ hm => (List.mem_filter.mp hm).1, by decide +kernel⟩

private theorem account (g : Patch) (h : g.Basic) (s : Signal) :
    g.charge (g.active s) + pay s g.outputs = 2 * pay s g.cells + pay s g.inputs := by
  obtain ⟨hn, _, hp⟩ := bookkeeping g h
  have hsum (L : List Site) :
      pay s (L.flatMap fun p => List.replicate (g.weight p) p) =
        ((L.filter s).map g.weight).sum := by
    induction L with
    | nil => rfl
    | cons p L ih =>
      rw [List.flatMap_cons, pay_append, ih]
      cases he : s p <;> simp [pay, he, List.countP_replicate]
  have he : pay s ((g.nodes.flatMap fun p => List.replicate (g.weight p) p) ++ g.outputs) =
      pay s (g.cells ++ g.cells ++ g.inputs) := hp.countP_eq s
  rw [pay_append, hsum, pay_append, pay_append, ← List.sum_toFinset _ (hn.filter s)] at he
  rw [Nat.two_mul]
  exact he

private theorem lower (g : Patch) (h : g.Basic) (s : Signal) (hs : Supported s)
    (hf : Covers s g.forced) :
    g.TightBound (g.active s) := by
  apply (certified g h).1
  · intro p hp
    have hmem := List.mem_toFinset.mp hp
    exact (g.active_iff s p).mpr
      ⟨List.mem_append_left _ ((bookkeeping g h).2.1 hmem), hf p hmem⟩
  · intro z hz ha
    have hmem := (List.mem_filter.mp hz).2
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hmem
    exact (hs z ((g.active_iff s z).mp ha).2).imp
      (fun hl => (g.active_iff s _).mpr ⟨hmem.1, hl⟩)
      (fun hb => (g.active_iff s _).mpr ⟨hmem.2, hb⟩)

/-- For any patch, the active set's port code reads the signal at candidate sites in the node
list and uses false at other candidates. -/
theorem read (g : Patch) (s : Signal) :
    g.ports (g.active s) = g.code fun z => g.nodes.contains z && s z := by
  apply congrArg g.code
  funext z
  rw [Bool.eq_iff_iff, decide_eq_true_eq, g.active_iff, Bool.and_eq_true, List.contains_iff_mem]

end Patch

namespace Piece

/-- Rectangle cells in the piece's frame. -/
def cells (b : Piece) := b.patch.cells.map b.frame.atSite

/-- Required sites in the piece's frame. -/
def forced (b : Piece) := b.patch.forced.map b.frame.atSite

/-- Active input sites in the piece's frame. -/
def inputs (b : Piece) := b.patch.inputs.map b.frame.atSite

/-- Active output sites in the piece's frame. -/
def outputs (b : Piece) := b.patch.outputs.map b.frame.atSite

/-- The fee assigned to the underlying patch. -/
def fee (b : Piece) := b.patch.fee

/-- Local patch nodes occupied by the signal after placement in the frame. -/
def localSet (b : Piece) (s : Signal) := b.patch.active (s ∘ b.frame.atSite)

/-- The patch charge of the occupied local nodes. -/
def charge (b : Piece) (s : Signal) := b.patch.charge (b.localSet s)

/-- The port code of the occupied local nodes. -/
def code (b : Piece) (s : Signal) := b.patch.ports (b.localSet s)

private theorem account (b : Piece) (h : b.patch.Basic) (s : Signal) :
    b.charge s + pay s b.outputs = 2 * pay s b.cells + pay s b.inputs := by
  simpa only [charge, localSet, cells, inputs, outputs, pay, List.countP_map]
    using b.patch.account h (s ∘ b.frame.atSite)

private theorem lower (b : Piece) (h : b.patch.Basic) (s : Signal) (hs : Supported s)
    (hf : Covers s b.forced) : b.patch.fee ≤ b.charge s ∧
      (b.patch.fee = b.charge s → b.code s ∈ b.patch.codes) := by
  exact b.patch.lower h _ (b.frame.pull hs) fun _ hp => hf _ (List.mem_map_of_mem hp)

end Piece

namespace Diagram

/-- The combined lists of input and output sites agree up to permutation. -/
def Balanced (L : List Piece) : Prop := (L.flatMap Piece.inputs).Perm (L.flatMap Piece.outputs)

/-- Sum of the fees of all pieces in the list. -/
def cost (L : List Piece) := (L.map Piece.fee).sum

/-- Every piece's charge under the signal equals its fee. -/
def Tight (L : List Piece) (s : Signal) := ∀ b ∈ L, b.fee = b.charge s

variable {L : List Piece} {s : Signal}

private theorem account (hb : Balanced L) (h : ∀ b ∈ L, b.patch.Basic) (s : Signal) :
    (L.map fun b => b.charge s).sum = 2 * pay s (L.flatMap Piece.cells) := by
  have hv : pay s (L.flatMap Piece.inputs) = pay s (L.flatMap Piece.outputs) := hb.countP_eq s
  apply Nat.add_right_cancel (m := pay s (L.flatMap Piece.outputs))
  conv_rhs => rw [← hv]
  clear hb hv
  induction L with
  | nil => rfl
  | cons b L ih =>
    have hi := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    have ha := b.account (h _ List.mem_cons_self) s
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, pay_append]
    omega

/-- For balanced pieces with basic patches, if the signal attains every fee, the total cost is
twice the number of occupied entries of the combined cell list. -/
theorem attain (hb : Balanced L) (h : ∀ b ∈ L, b.patch.Basic) (ht : Tight L s) :
    cost L = 2 * pay s (L.flatMap Piece.cells) := by
  rw [← account hb h]
  exact congrArg List.sum (List.map_congr_left ht)

/-- For a balanced list of basic pieces and a supported signal covering all forced sites, if
twice the occupied cell count with multiplicities is at most the total cost, each piece attains
its fee and has a listed port code. -/
theorem tight_of_budget (hb : Balanced L) (h : ∀ b ∈ L, b.patch.Basic)
    (hs : Supported s) (hf : Covers s (L.flatMap Piece.forced))
    (hk : 2 * pay s (L.flatMap Piece.cells) ≤ cost L) :
    Tight L s ∧ ∀ b ∈ L, b.code s ∈ b.patch.codes := by
  have hl (b) (hm : b ∈ L) := Piece.lower b (h b hm) s hs fun z hz =>
    hf z (List.mem_flatMap.mpr ⟨b, hm, hz⟩)
  have ht : Tight L s := by
    intro b hm
    by_contra hne
    have hlt := List.sum_lt_sum Piece.fee (fun p => p.charge s) (l := L)
      (fun a ha => (hl a ha).1) ⟨b, hm, lt_of_le_of_ne (hl b hm).1 hne⟩
    exact hlt.not_ge ((account hb h s).le.trans hk)
  exact ⟨ht, fun b hm => (hl b hm).2 (ht b hm)⟩

end Diagram

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence
