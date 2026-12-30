/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module


public import CSLibExt.Complexity.NPComplete.RectilinearSteinerTree.Signals

/-!
# From contact coverage to a Steiner tree

Add the four chosen neighbors in every cell. The input and relay switches connect
the background pieces, and every other choice reaches at least one of those pieces.
Contact coverage then reaches every terminal. Together with the extraction argument
this proves the exact length threshold for the padded mask.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree.Board

open Patch Patch.Zone Finset

local notation "Pt" => (ℤ × ℤ)
open Cslib.Complexity.DenseSAT
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.Construction

/-- The chosen neighbor of each forced group. -/
def chosen (s : ℕ → ℕ → State) (k : Loc × Guard) :=
  place k.1 (hole k.2 (pick (s k.1.1 k.1.2) k.2))

/-- Complete the array with one neighbor per key. -/
def layout (b : Board) (s : ℕ → ℕ → State) := b.terminals ∪ b.keys.image (chosen s)

/-- For a predicate on the lattice, record where it holds throughout a zone. -/
def Whole (b : Board) (p : Pt → Prop) (d : Loc) (z : Zone) :=
  ∀ q ∈ piece (b.mode d) z, p (place d q)

variable {b : Board} {s : ℕ → ℕ → State} {p : Pt → Prop} {d : Loc} {z : Zone}

private theorem whole_iff (st : Stable (b.layout s) p) (hd : d ∈ b.cells) {q : Loc}
    (hq : q ∈ piece (b.mode d) z) : b.Whole p d z ↔ p (place d q) := by
  have h := ordered_const (piece_info (b.mode d) z).2.1 (fun r ↦ p (place d r))
  simp only [List.mem_reverse] at h
  have eq := h fun r hr t ht hn ↦ st _ (mem_union_left _ (mem_piece hd hr))
    _ (mem_union_left _ (mem_piece hd ht)) (adjacent_iff.mpr hn)
  exact ⟨fun h ↦ h q hq, fun h r hr ↦ (eq _ hq _ hr).mp h⟩

private theorem whole_wiring (st : Stable (b.layout s) p) : b.Wiring (b.Whole p) := by
  apply Respects.wiring
  intro d hd e he z t r hr q hq step
  rw [whole_iff st hd hr, whole_iff st he hq]
  exact st _ (mem_union_left _ (mem_piece hd hr)) _ (mem_union_left _ (mem_piece he hq)) step

private theorem whole_contacts (st : Stable (b.layout s) p) (hd : d ∈ b.cells)
    {g : Guard} (hz : z ∈ b.Reach s d g) :
    b.Whole p d z ↔ p (chosen s (d, g)) := by
  obtain ⟨a, ha, hn⟩ := hole_contacts _ _ _ z hz
  rw [whole_iff st hd ha]
  exact (st _ (mem_union_right _ (mem_image.mpr ⟨(d, g), mem_keys.mpr hd, rfl⟩))
    _ (mem_union_left _ (mem_piece hd ha)) (adjacent_iff.mpr hn)).symm

/-- The layout with the selected neighbors is unit-connected on a board of positive
dimensions if the choices cover all components of the terminal wiring. -/
theorem layout_joined (hr : 0 < b.rows) (hw : 0 < b.width)
    (h : b.Covered s) : Joined (b.layout s) := by
  intro p st
  let a := chosen s ((0, 0), .left)
  let q (x : Pt) := p x ↔ p a
  have step : Stable (b.layout s) q := by
    intro x hx y hy edge
    exact iff_congr (st _ hx _ hy edge) Iff.rfl
  have w := whole_wiring step
  have left (d : Loc) (hd : d ∈ b.cells) :
      (b.Whole q d nw ↔ q (chosen s (d, .left))) ∧
      (b.Whole q d sw ↔ q (chosen s (d, .left))) :=
    ⟨whole_contacts step hd (by simp [Reach, contacts]),
      whole_contacts step hd (by simp [Reach, contacts])⟩
  have relay (d : Loc) (hd : d ∈ b.cells) :
      (b.Whole q d middle ↔ q (chosen s (d, .relay))) ∧
      (b.Whole q d ne ↔ q (chosen s (d, .relay))) :=
    ⟨whole_contacts step hd (by simp [Reach, contacts]),
      whole_contacts step hd (by simp [Reach, contacts])⟩
  have frame := background w (fun d hd ↦
    ⟨(left d hd).1.trans (left d hd).2.symm, (relay d hd).1.trans (relay d hd).2.symm⟩)
    hr hw ((left _ (mem_cells.mpr ⟨hr, hw⟩)).1.mpr Iff.rfl)
  have holes (d : Loc) (hd : d ∈ b.cells) (g : Guard) : q (chosen s (d, g)) := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := frame d hd
    cases g with
    | left => exact (left _ hd).1.mp h₁
    | relay => exact (relay _ hd).1.mp h₃
    | upper => exact (whole_contacts step hd (by simp [Reach, contacts] :
        ne ∈ b.Reach s d .upper)).mp h₄
    | cross =>
      have hc := whole_contacts step hd (g := .cross)
        (z := if (s d.1 d.2).h then (if (s d.1 d.2).v then se else ne)
          else (if (s d.1 d.2).v then sw else middle)) (.tail _ (.tail _ (.tail _ (.head _))))
      apply hc.mp
      split_ifs <;> assumption
  have all := h _ w fun d hd g z hz ↦ (whole_contacts step hd hz).mpr (holes d hd g)
  have complete (x : Pt) (hx : x ∈ b.layout s) : q x := by
    rcases mem_union.mp hx with ht | he
    · obtain ⟨d, hd, z, r, hr, rfl⟩ := mem_terminals.mp ht
      exact all d hd z r hr
    obtain ⟨⟨d, g⟩, hk, rfl⟩ := mem_image.mp he
    exact holes d (mem_keys.mp hk) g
  exact fun x hx y hy ↦ (complete x hx).trans (complete y hy).symm

/-- On a board of positive dimensions, contact coverage suffices for the array
budget, since each key adds at most one point. -/
theorem feasible_of_covered (hr : 0 < b.rows) (hw : 0 < b.width)
    (h : b.Covered s) : RectilinearSteinerTreeFeasible b.instanceOf := by
  refine (feasible_iff hr hw).mpr ⟨b.layout s, subset_union_left, layout_joined hr hw h, ?_⟩
  refine (card_le_card (t := b.keys.image (chosen s)) ?_).trans card_image_le
  intro x hx
  obtain ⟨inLayout, outside⟩ := mem_sdiff.mp hx
  exact (mem_union.mp inLayout).resolve_left outside

/-- With at least one clause and a positive width bounding every clause length,
the lattice instance for the padded mask is feasible exactly for satisfiable formulas. -/
theorem feasible_padded {n : ℕ} (hn : 0 < n) {φ : CNF} (hm : 0 < φ.length)
    (hφ : ∀ c ∈ φ, c.length ≤ n) :
    RectilinearSteinerTreeFeasible (instanceOf ⟨φ.length, n, paddedBits n φ⟩) ↔
    ∃ a, cnfSat φ a := by
  rw [← runs_iff_cnfSat hn hφ]
  have hw : 0 < (Board.mk φ.length n (paddedBits n φ)).width := by simp [width, hn]
  constructor
  · intro h
    obtain ⟨s, hs⟩ := covered_of_feasible hm hw h
    exact ⟨s, hs.runs⟩
  · rintro ⟨s, hs⟩
    exact feasible_of_covered hm hw (covered_of_runs hs)

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree.Board
