/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module


public import CSLibExt.Complexity.NPComplete.RectilinearSteinerTree.Wiring

/-!
# Accounting for arbitrary points in a solution

Connectivity forces a neighbor of every isolated group. A neighbor has a unique
group and, even off the proposed layout, can only reach the pieces of one designated
choice. The bound on the number of extra sites makes this accounting exhaustive.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree.Board

open Patch Patch.Zone Finset

local notation "Pt" => (ℤ × ℤ)

/-- An extra point is assigned to the isolated group that it meets. -/
def Sees (b : Board) (k : Loc × Guard) (x : Pt) : Prop :=
  ∃ p ∈ piece (b.mode k.1) (lock k.2), rectilinear (place k.1 p) x ≤ 1

/-- A choice for each of the four groups in a cell. -/
def pick (a : State) : Guard → Bool × Bool
  | .cross => (a.h, a.v)
  | .left => (a.x, false)
  | .upper => (a.y, false)
  | .relay => (a.z, false)

def Reach (b : Board) (s : ℕ → ℕ → State) (d : Loc) (g : Guard) :=
  contacts (b.mode d) g (pick (s d.1 d.2) g)

/-- A predicate closed under the fixed connections is forced everywhere if it holds
at all contacts of the chosen holes. -/
def Covered (b : Board) (s : ℕ → ℕ → State) : Prop :=
  ∀ f, b.Wiring f → (∀ d ∈ b.cells, ∀ g, ∀ z ∈ b.Reach s d g, f d z) →
    ∀ d ∈ b.cells, ∀ z, f d z

variable {b : Board} {v : Finset Pt} {d : Loc} {g : Guard} {x : Pt}

private theorem fill (sub : b.terminals ⊆ v) (j : Joined v) (f : Loc → Zone → Prop)
    (hf : b.Wiring f)
    (extra : ∀ x ∈ v \ b.terminals, ∀ e ∈ b.cells, ∀ z, ∀ p ∈ piece (b.mode e) z,
      rectilinear (place e p) x ≤ 1 → f e z)
    (start : ∃ d ∈ b.cells, ∃ z, f d z) :
    ∀ d ∈ b.cells, ∀ z, f d z := by
  let P (x : Pt) := ∀ d ∈ b.cells, ∀ z, ∀ p ∈ piece (b.mode d) z, place d p = x → f d z
  have transfer (x y : Pt) (hx : x ∈ v) (step : rectilinear y x ≤ 1) (px : P x) : P y := by
    rintro d hd z p hp rfl
    by_cases ht : x ∈ b.terminals
    · obtain ⟨e, he, t, q, hq, rfl⟩ := mem_terminals.mp ht
      exact (hf.respects d hd e he z t p hp q hq step).mpr (px e he t q hq rfl)
    exact extra x (mem_sdiff.mpr ⟨hx, ht⟩) d hd z p hp step
  have st : Stable v P := by
    intro x hx y hy h
    exact ⟨transfer x y hx (by simpa [rectilinear, abs_sub_comm] using h), transfer y x hy h⟩
  obtain ⟨d, hd, z, hz⟩ := start
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ (piece_info (b.mode d) z).1
  have init : P (place d p) := by
    intro e he t q hq eq
    exact (hf.respects d hd e he z t p hp q hq (by rw [eq]; simp [rectilinear])).mp hz
  intro e he t
  obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ (piece_info (b.mode e) t).1
  have := (j P st _ (sub (mem_piece hd hp)) _ (sub (mem_piece he hq))).mp init
  exact this e he t q hq rfl

/-- In a unit-connected finite superset of all board terminals, every isolated
group of each cell has a nonterminal neighbor in that superset. -/
theorem needs (sub : b.terminals ⊆ v) (j : Joined v) (hd : d ∈ b.cells) (g : Guard) :
    ∃ x ∈ v \ b.terminals, b.Sees (d, g) x := by
  by_contra hn
  let f (e : Loc) (z : Zone) := ¬(e = d ∧ z = lock g)
  have w : b.Wiring f := by constructor <;> simp [f]
  have all := fill sub j f w (by
    rintro x hx e he t p hp step ⟨rfl, rfl⟩
    exact hn ⟨x, hx, p, hp, step⟩) ⟨d, hd, west, by simp [f]⟩
  exact all d hd (lock g) ⟨rfl, rfl⟩

private theorem Sees.reading {k : Loc × Guard} (h : b.Sees k x) :
    ∃ a : Bool × Bool, (k.2 ≠ .cross → a.2 = false) ∧
      ∀ e z, ∀ p ∈ piece (b.mode e) z, rectilinear (place e p) x ≤ 1 →
        e = k.1 ∧ z ∈ contacts (b.mode k.1) k.2 a := by
  obtain ⟨p, hp, h⟩ := h
  obtain ⟨q, hq, rfl, inside⟩ := local_neighbor hp h
  refine ⟨Patch.read k.2 q, by cases k.2 <;> simp [Patch.read], ?_⟩
  intro e z r hr edge
  have step : rectilinear (place k.1 q) (place e r) ≤ 1 := by
    simpa [rectilinear, abs_sub_comm] using edge
  have eq := close_inside hr step inside
  subst e
  exact ⟨rfl, read_contacts _ _ _ p hp q hq r hr (adjacent_iff.mp step)⟩

/-- A point can see at most one isolated group, including across cell boundaries. -/
theorem Sees.unique {k l : Loc × Guard} (h : b.Sees k x) (h' : b.Sees l x) : k = l := by
  obtain ⟨a, -, ha⟩ := h.reading
  obtain ⟨p, hp, hn⟩ := h'
  obtain ⟨he, hg⟩ := ha _ _ p hp hn
  exact Prod.ext he.symm (lock_contact_iff.mp hg).symm

/-- The bound saturates the injection obtained from `needs`, by
`Finset.card_image_iff` and `Finset.eq_of_subset_of_card_le`. -/
private theorem selection (sub : b.terminals ⊆ v) (j : Joined v)
    (cost : (v \ b.terminals).card ≤ b.keys.card) :
    ∃ a : Loc × Guard → Pt, (∀ k ∈ b.keys, b.Sees k (a k)) ∧
      ∀ x ∈ v \ b.terminals, ∃ k ∈ b.keys, a k = x := by
  have ex : ∀ k ∈ b.keys, ∃ x ∈ v \ b.terminals, b.Sees k x :=
    fun k hk ↦ needs sub j (mem_keys.mp hk) k.2
  choose! a ha see using ex
  have inj : Set.InjOn a ↑b.keys := by
    intro k hk l hl e
    exact (see k hk).unique (e.symm ▸ see l hl)
  have sub' : b.keys.image a ⊆ v \ b.terminals := image_subset_iff.mpr ha
  have eq := eq_of_subset_of_card_le sub' (cost.trans (card_image_iff.mpr inj).ge)
  exact ⟨a, see, fun x hx ↦ mem_image.mp (eq.symm ▸ hx)⟩

/-- A feasible positive-dimensional array admits choices whose contacts meet
every component of the terminal wiring. -/
theorem covered_of_feasible (hr : 0 < b.rows) (hw : 0 < b.width)
    (h : RectilinearSteinerTreeFeasible b.instanceOf) : ∃ s, b.Covered s := by
  obtain ⟨v, sub, j, cost⟩ := (feasible_iff hr hw).mp h
  obtain ⟨a, see, surj⟩ := selection sub j cost
  choose! r bit bound using fun k hk ↦ (see k hk).reading
  let s (i c : ℕ) : State :=
    ⟨(r ((i, c), .cross)).1, (r ((i, c), .cross)).2,
      (r ((i, c), .left)).1, (r ((i, c), .upper)).1, (r ((i, c), .relay)).1⟩
  have pick_eq (d : Loc) (hd : d ∈ b.cells) (g : Guard) : pick (s d.1 d.2) g = r (d, g) := by
    cases g with
    | cross => rfl
    | _ => exact Prod.ext rfl (bit _ (mem_keys.mpr hd) (by simp)).symm
  refine ⟨s, fun f w hit ↦ fill sub j f w ?_ ?_⟩
  · intro x hx e he z p hp step
    obtain ⟨⟨d, g⟩, hk, rfl⟩ := surj x hx
    obtain ⟨eq, reach⟩ := bound (d, g) hk e z p hp step
    change e = d at eq
    subst e
    apply hit d he g z
    rw [Reach, pick_eq d he]
    exact reach
  · have hd : (0, 0) ∈ b.cells := mem_cells.mpr ⟨hr, hw⟩
    exact ⟨_, hd, lock .left, hit _ hd .left _ (lock_contact_iff.mpr rfl)⟩

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree.Board
