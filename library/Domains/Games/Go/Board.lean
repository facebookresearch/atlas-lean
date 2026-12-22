/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

@[expose] public section

/-!
# Rectangular Go boards and certified finite flood fill

The board is `Fin rows × Fin cols → Option Color`. Linear boards are included.
Zero dimensions are allowed as a mathematical degenerate case; ordinary games
can add positive-dimension hypotheses. Components are computed by finite closure,
and their membership is proved equivalent to Mathlib graph reachability.
-/

namespace Go

inductive Color where
  | black | white
  deriving DecidableEq, Repr, Inhabited

def Color.other : Color → Color
  | .black => .white
  | .white => .black

@[simp] theorem Color.other_other (c : Color) : c.other.other = c := by cases c <;> rfl
@[simp] theorem Color.other_ne (c : Color) : c.other ≠ c := by cases c <;> decide

abbrev Point (rows cols : Nat) := Fin rows × Fin cols
abbrev Board (rows cols : Nat) := Point rows cols → Option Color

def Adjacent {rows cols : Nat} (p q : Point rows cols) : Prop :=
  (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
  (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val))

instance {rows cols : Nat} : DecidableRel (@Adjacent rows cols) := fun _ _ =>
  inferInstanceAs (Decidable (_ ∨ _))

theorem adjacent_symm {rows cols : Nat} {p q : Point rows cols} :
    Adjacent p q → Adjacent q p := by
  intro h
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact Or.inl ⟨h.symm, h'.symm⟩
  · exact Or.inr ⟨h.symm, h'.symm⟩

@[simp] theorem not_adjacent_self {rows cols : Nat} (p : Point rows cols) :
    ¬ Adjacent p p := by simp [Adjacent]

namespace Board

variable {rows cols : Nat}

def empty : Board rows cols := fun _ => none
def set (b : Board rows cols) (p : Point rows cols) (c : Option Color) : Board rows cols :=
  Function.update b p c
def erase (b : Board rows cols) (s : Finset (Point rows cols)) : Board rows cols :=
  fun p => if p ∈ s then none else b p

@[simp] theorem set_self (b : Board rows cols) (p : Point rows cols) (c : Option Color) :
    b.set p c p = c := by simp [set]

@[simp] theorem erase_mem (b : Board rows cols) {s : Finset (Point rows cols)}
    {p : Point rows cols} (h : p ∈ s) : b.erase s p = none := by simp [erase, h]

def neighbors (p : Point rows cols) : Finset (Point rows cols) :=
  Finset.univ.filter (Adjacent p)

def colorGraph (b : Board rows cols) : SimpleGraph (Point rows cols) where
  Adj p q := Adjacent p q ∧ b p = b q
  symm := ⟨fun _ _ h => ⟨adjacent_symm h.1, h.2.symm⟩⟩
  loopless := ⟨fun p h => not_adjacent_self p h.1⟩

instance (b : Board rows cols) : DecidableRel b.colorGraph.Adj := fun _ _ =>
  inferInstanceAs (Decidable (_ ∧ _))

/-- One simultaneous closure step, using only finite decidable tests. -/
def expand (b : Board rows cols) (s : Finset (Point rows cols)) : Finset (Point rows cols) :=
  s ∪ Finset.univ.filter (fun q => ∃ p ∈ s, b.colorGraph.Adj p q)

def flood (b : Board rows cols) (p : Point rows cols) : Nat → Finset (Point rows cols)
  | 0 => {p}
  | n + 1 => b.expand (b.flood p n)

theorem subset_expand (b : Board rows cols) (s : Finset (Point rows cols)) :
    s ⊆ b.expand s := Finset.subset_union_left

theorem flood_card_or_fixed (b : Board rows cols) (p : Point rows cols) (n : Nat) :
    n + 1 ≤ (b.flood p n).card ∨ b.expand (b.flood p n) = b.flood p n := by
  induction n with
  | zero => exact Or.inl (by simp [flood])
  | succ n ih =>
      rcases ih with size | fixed
      · by_cases fixed : b.expand (b.flood p n) = b.flood p n
        · exact Or.inr (by simp only [flood, fixed])
        · have strict : b.flood p n ⊂ b.expand (b.flood p n) :=
            ⟨b.subset_expand _, fun h => fixed (Finset.Subset.antisymm h (b.subset_expand _))⟩
          have growth := Finset.card_lt_card strict
          exact Or.inl (by simp only [flood]; omega)
      · exact Or.inr (by simp only [flood, fixed])

/-- A full-board number of rounds always reaches a fixed point. -/
theorem flood_fixed (b : Board rows cols) (p : Point rows cols) :
    b.expand (b.flood p (rows * cols)) = b.flood p (rows * cols) := by
  rcases b.flood_card_or_fixed p (rows * cols) with size | fixed
  · have bound : (b.flood p (rows * cols)).card ≤ rows * cols := by
      simpa using Finset.card_le_card (Finset.subset_univ (b.flood p (rows * cols)))
    omega
  · exact fixed

def component (b : Board rows cols) (p : Point rows cols) : Finset (Point rows cols) :=
  b.flood p (rows * cols)

theorem flood_sound (b : Board rows cols) (p : Point rows cols) (n : Nat) :
    ∀ q ∈ b.flood p n, b.colorGraph.Reachable p q := by
  induction n with
  | zero =>
      intro q h
      simp only [flood, Finset.mem_singleton] at h
      subst q
      exact SimpleGraph.Reachable.refl (G := b.colorGraph) p
  | succ n ih =>
      intro q h
      rcases Finset.mem_union.mp h with h | h
      · exact ih q h
      · obtain ⟨r, hr, edge⟩ := (Finset.mem_filter.mp h).2
        exact (ih r hr).trans edge.reachable

theorem root_mem_flood (b : Board rows cols) (p : Point rows cols) (n : Nat) :
    p ∈ b.flood p n := by
  induction n with
  | zero => simp [flood]
  | succ n ih => exact b.subset_expand _ ih

theorem component_closed (b : Board rows cols) {p q r : Point rows cols}
    (hq : q ∈ b.component p) (edge : b.colorGraph.Adj q r) : r ∈ b.component p := by
  have h : r ∈ b.expand (b.component p) :=
    Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hq, edge⟩)
  simpa only [component, b.flood_fixed p] using h

/-- The executable component is exactly the mathematical connected component. -/
theorem mem_component_iff (b : Board rows cols) (p q : Point rows cols) :
    q ∈ b.component p ↔ b.colorGraph.Reachable p q := by
  constructor
  · exact b.flood_sound p (rows * cols) q
  · intro h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact b.root_mem_flood p _
    | tail _ edge ih => exact b.component_closed ih edge

theorem component_color (b : Board rows cols) {p q : Point rows cols}
    (h : q ∈ b.component p) : b p = b q := by
  have reach := (b.mem_component_iff p q).mp h
  rw [SimpleGraph.reachable_iff_reflTransGen] at reach
  clear h
  induction reach with
  | refl => rfl
  | tail _ edge ih => exact ih.trans edge.2

def liberties (b : Board rows cols) (s : Finset (Point rows cols)) : Finset (Point rows cols) :=
  Finset.univ.filter (fun q => b q = none ∧ ∃ p ∈ s, Adjacent p q)

def capturedBy (b : Board rows cols) (mover : Color) (p : Point rows cols) :
    Finset (Point rows cols) :=
  (neighbors p).biUnion fun q =>
    if b q = some mover.other ∧ b.liberties (b.component q) = ∅ then b.component q else ∅

end Board
end Go
