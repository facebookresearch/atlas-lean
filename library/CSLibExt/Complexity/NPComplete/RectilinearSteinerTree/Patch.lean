/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module


public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Fintype.Basic

/-!
# A lattice crossing with a literal tap

Coordinates increase to the right and down. Each cell has four isolated terminal groups.
A corner of the central H (rotated a quarter turn) chooses two outgoing bits. A neighbor
of each of the three isolated singletons chooses an input or a relay bit. The five
background pieces let a choice connect to the rest of the array.

The lists within each piece visit every site after one of its neighbors, except for
the first. The checks below include *all* possible neighbors of each isolated group.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree.Patch

/-- Coordinates relative to the upper left corner of a 26 by 31 rectangle. -/
abbrev Loc := ℕ × ℕ

/-- An isolated group of terminals requiring one extra neighbor. -/
inductive Guard
  | cross | left | upper | relay
  deriving DecidableEq

/-- The four isolated groups, seven signal paths, and five background regions. -/
inductive Zone
  | lock (g : Guard)
  | west | east | north | south | above | prev | tube
  | nw | sw | ne | se | middle
  deriving DecidableEq

/-- Interior vertical input or a top-row link to the right or left. -/
inductive Cap
  | down | right | left
  deriving DecidableEq

/-- Local parameters are the top connection, literal bit, and two end flags. -/
structure Mode where
  cap : Cap
  tap : Bool
  last : Bool
  bottom : Bool
  deriving DecidableEq

open Zone

def zones : List Zone := [.lock .cross, .lock .left, .lock .upper, .lock .relay,
  west, east, north, south, above, prev, tube, nw, sw, ne, se, middle]

/-- The coordinates in each zone, including connections to adjacent cells. -/
def piece (m : Mode) : Zone → List Loc
  | lock .cross =>
      [(15, 19), (15, 20), (15, 21), (15, 22), (15, 23), (15, 24), (15, 25), (14, 19), (13, 19),
        (16, 19), (17, 19), (14, 25), (13, 25), (16, 25), (17, 25)]
  | lock .left =>
      [(5, 22)]
  | lock .upper =>
      [(15, 7)]
  | lock .relay =>
      [(15, 13)]
  | west =>
      [(7, 22), (8, 22), (9, 22), (10, 22), (11, 22), (12, 22), (12, 21), (12, 20), (12, 23),
        (12, 24)] ++
      (if m.tap then [(8, 21), (8, 20), (8, 19), (8, 18), (8, 17), (8, 16), (8, 15), (8, 14),
        (8, 13), (8, 12), (8, 11), (8, 10), (8, 9), (8, 8), (9, 8), (10, 8), (11, 8), (12, 8),
        (13, 8), (14, 8)] else [])
  | east =>
      [(18, 22), (19, 22), (20, 22), (21, 22), (22, 22), (23, 22), (18, 21), (18, 20), (18, 23),
        (18, 24)] ++
      (if !m.last then [(24, 22), (25, 22)] else [])
  | north =>
      [(15, 15), (15, 16), (15, 17), (14, 17), (13, 17), (12, 17), (12, 18), (16, 17), (17, 17),
        (18, 17), (18, 18)]
  | south =>
      [(15, 30), (15, 29), (15, 28), (15, 27), (14, 27), (13, 27), (12, 27), (12, 26), (16, 27),
        (17, 27), (18, 27), (18, 26)]
  | above =>
      [(15, 5), (15, 4), (15, 3)] ++
      (if m.cap == .down then [(15, 2), (15, 1), (15, 0)] else []) ++
      (if m.cap == .right then [(16, 3), (17, 3), (18, 3), (19, 3), (20, 3), (21, 3), (22, 3),
        (23, 3), (24, 3), (25, 3)] else []) ++
      (if m.cap == .left then [(14, 3), (13, 3), (12, 3), (11, 3), (10, 3), (9, 3), (8, 3),
        (7, 3), (6, 3), (5, 3), (4, 3), (3, 3), (2, 3), (1, 3), (0, 3)] else [])
  | prev =>
      [(3, 22), (2, 22), (1, 22), (0, 22)]
  | tube =>
      [(15, 9), (15, 10), (15, 11)]
  | nw =>
      [(0, 19), (1, 19), (2, 19), (3, 19), (4, 19), (5, 19), (6, 19), (6, 20), (6, 21), (4, 20),
        (4, 21)] ++
      (if m.cap == .down then [(3, 18), (3, 17), (3, 16), (3, 15), (3, 14), (3, 13), (3, 12),
        (3, 11), (3, 10), (3, 9), (3, 8), (3, 7), (3, 6), (3, 5), (3, 4), (3, 3), (3, 2),
        (3, 1), (3, 0)] else [])
  | sw =>
      [(0, 25), (1, 25), (2, 25), (3, 25), (4, 25), (5, 25), (6, 25), (6, 24), (6, 23), (4, 24),
        (4, 23), (7, 25), (8, 25), (9, 25), (10, 25), (11, 25), (3, 26), (3, 27), (3, 28),
        (3, 29), (3, 30), (10, 26), (10, 27), (10, 28), (10, 29), (10, 30)] ++
      (if m.bottom then [(11, 30), (12, 30), (13, 30), (14, 30)] else [])
  | ne =>
      [(19, 19), (20, 19), (21, 19), (22, 19), (23, 19), (24, 19), (25, 19), (20, 18), (20, 17),
        (20, 16), (20, 15), (20, 14), (20, 13), (20, 12), (20, 11), (20, 10), (20, 9), (20, 8),
        (20, 7), (20, 6), (19, 12), (18, 12), (17, 12), (16, 12), (17, 13), (17, 14), (16, 14),
        (19, 8), (18, 8), (17, 8), (16, 8), (19, 6), (18, 6), (17, 6), (16, 6)] ++
      (if m.cap == .down then [(20, 5), (20, 4), (20, 3), (20, 2), (20, 1), (20, 0)] else []) ++
      (if m.last then [(25, 20), (25, 21), (25, 22), (25, 23), (25, 24)] else [])
  | se =>
      [(19, 25), (20, 25), (21, 25), (22, 25), (23, 25), (24, 25), (25, 25), (20, 26), (20, 27),
        (20, 28), (20, 29), (20, 30)] ++
      (if m.bottom then [(19, 30), (18, 30), (17, 30), (16, 30)] else [])
  | middle =>
      [(11, 19), (10, 19), (10, 18), (10, 17), (10, 16), (10, 15), (10, 14), (10, 13), (10, 12),
        (11, 12), (12, 12), (13, 12), (14, 12), (13, 13), (13, 14), (14, 14)]

/-- All terminals of a single cell in emission order. -/
def sites (m : Mode) : List Loc := zones.flatMap (piece m)

def near (a b : Loc) : Bool :=
  decide (a.1 - b.1 + (b.1 - a.1) + (a.2 - b.2) + (b.2 - a.2) ≤ 1)

/-- A designated extra point. The crossing uses both bits and a switch uses the first. -/
def hole (g : Guard) (x : Bool × Bool) : Loc :=
  match g with
  | .cross => (if x.1 then 18 else 12, if x.2 then 25 else 19)
  | .left => (if x.1 then 6 else 4, 22)
  | .upper => (15, if x.1 then 8 else 6)
  | .relay => (15, if x.1 then 14 else 12)

/-- Assign an arbitrary neighbor to a designated position. -/
def read (g : Guard) (q : Loc) : Bool × Bool :=
  match g with
  | .cross => (decide (15 ≤ q.1), decide (22 ≤ q.2))
  | .left => (decide (5 ≤ q.1), false)
  | .upper => (decide (7 ≤ q.2), false)
  | .relay => (decide (13 ≤ q.2), false)

/-- The pieces joined by choosing a particular hole. -/
def contacts (m : Mode) (g : Guard) (x : Bool × Bool) : List Zone :=
  lock g :: match g with
  | .cross => [if x.1 then east else west, if x.2 then south else north,
      if x.1 then (if x.2 then se else ne) else (if x.2 then sw else middle)]
  | .left => [nw, sw, if x.1 then west else prev]
  | .upper => [ne, if x.1 then tube else above] ++
      if x.1 && m.tap then [west] else []
  | .relay => [middle, ne, if x.1 then north else tube]

def neighbors (p : Loc) : List Loc :=
  [p, (p.1 - 1, p.2), (p.1 + 1, p.2), (p.1, p.2 - 1), (p.1, p.2 + 1)]

def ordered : List Loc → Bool
  | [] => true
  | a :: l => l.isEmpty || (l.any (near a) && ordered l)

/-- All possible local configurations. -/
def modes : List Mode :=
  [.down, .right, .left].flatMap fun (a : Cap) ↦
    [false, true].flatMap fun b ↦ [false, true].flatMap fun c ↦
      [false, true].map fun d ↦ ⟨a, b, c, d⟩

theorem mem_modes (m : Mode) : m ∈ modes := by
  rcases m with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem mem_zones (z : Zone) : z ∈ zones := by
  cases z with
  | lock g => cases g <;> decide
  | _ => decide

theorem mem_sites {p : Loc} {m : Mode} : p ∈ sites m ↔ ∃ z, p ∈ piece m z := by
  simp [sites, mem_zones]

theorem near_iff {p q : Loc} : near p q ↔ q ∈ neighbors p := by
  simp only [near, neighbors, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false,
    Prod.ext_iff]
  omega

theorem ordered_const {l : List Loc} (h : ordered l) (p : Loc → Prop)
    (st : ∀ a ∈ l, ∀ b ∈ l, near a b → (p a ↔ p b)) :
    ∀ a ∈ l, ∀ b ∈ l, p a ↔ p b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rcases l with _ | ⟨b, l⟩
    · simp
    simp only [ordered, List.isEmpty_cons, Bool.false_or, Bool.and_eq_true,
      List.any_eq_true] at h
    obtain ⟨⟨c, hc, e⟩, ho⟩ := h
    have step := ih ho fun x hx y hy ↦ st _ (.tail _ hx) _ (.tail _ hy)
    have same : ∀ x ∈ a :: b :: l, p x ↔ p c := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact st _ (.head _) _ (.tail _ hc) e
      · exact step _ hx _ hc
    exact fun x hx y hy ↦ (same x hx).trans (same y hy).symm

theorem lock_contact_iff {m : Mode} {g k : Guard} {x : Bool × Bool} :
    lock k ∈ contacts m g x ↔ k = g := by
  rcases x with ⟨a, b⟩
  cases g <;> cases a <;> cases b <;> simp [contacts]

theorem lock_interior (m : Mode) (g : Guard) :
    ∀ p ∈ piece m (lock g), 2 ≤ p.1 ∧ p.1 < 24 ∧ 2 ≤ p.2 ∧ p.2 < 29 := by
  cases g <;> simp only [piece] <;> decide +kernel

theorem piece_info (m : Mode) (z : Zone) : piece m z ≠ [] ∧
    ordered (piece m z).reverse ∧ ∀ p ∈ piece m z, p.1 < 26 ∧ p.2 < 31 := by
  suffices h : ∀ m ∈ modes, ∀ z ∈ zones, piece m z ≠ [] ∧
      ordered (piece m z).reverse ∧ ∀ p ∈ piece m z, p.1 < 26 ∧ p.2 < 31 from
    h m (mem_modes m) z (mem_zones z)
  decide +kernel

/-- Row-major bit index in a cell. -/
def mark (p : Loc) : ℕ := 26 * p.2 + p.1

/-- Mask of occupied sites and a bit certifying no repeated index. -/
def flags (l : List Loc) : ℕ × Bool :=
  l.foldr (fun p r ↦ (r.1 ||| 2 ^ mark p, r.2 && !r.1.testBit (mark p))) (0, true)

/-- Membership sets the corresponding bit, by `Nat.testBit_or`. -/
theorem flags_mem {p : Loc} {l : List Loc} (h : p ∈ l) :
    (flags l).1.testBit (mark p) := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    change ((flags l).1 ||| 2 ^ mark a).testBit (mark p)
    rw [Nat.testBit_or]
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · simp [ih h]

private theorem flags_nodup {l : List Loc} (h : (flags l).2) : l.Nodup := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    change ((flags l).2 && !(flags l).1.testBit (mark a)) = true at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨t, u⟩ := h
    refine List.nodup_cons.mpr ⟨fun ha ↦ ?_, ih t⟩
    simp [flags_mem ha] at u

/-- Each site is emitted once, including for cells on two boundaries. -/
theorem sites_nodup (m : Mode) : (sites m).Nodup := by
  have h : (modes.all fun m ↦ (flags (sites m)).2) = true := by decide +kernel
  exact flags_nodup (List.all_eq_true.mp h m (mem_modes m))

/-- Every indicated contact has a neighboring terminal at the specified hole. -/
theorem hole_contacts (m : Mode) (g : Guard) (x : Bool × Bool) :
    ∀ z ∈ contacts m g x, ∃ a ∈ piece m z, near (hole g x) a := by
  have h :
      (modes.all fun m ↦ [Guard.cross, .left, .upper, .relay].all fun g ↦
        [(false, false), (false, true), (true, false), (true, true)].all fun x ↦
          (contacts m g x).all fun z ↦ (piece m z).any (near (hole g x))) = true := by
    decide +kernel
  have hh := List.all_eq_true.mp h m (mem_modes m)
  have hg := List.all_eq_true.mp hh g (by cases g <;> decide)
  have hx := List.all_eq_true.mp hg x (by rcases x with ⟨a, b⟩; cases a <;> cases b <;> decide)
  simpa only [List.all_eq_true, List.any_eq_true] using hx

/-- If a neighbor of a guard site reaches a site of a zone in the same cell, that
zone occurs among the contacts of the designated choice read from the neighbor. -/
theorem read_contacts (m : Mode) (g : Guard) (z : Zone) :
    ∀ a ∈ piece m (lock g), ∀ p ∈ neighbors a, ∀ b ∈ piece m z,
      near p b → z ∈ contacts m g (read g p) := by
  have h :
      (modes.all fun m ↦ [Guard.cross, .left, .upper, .relay].all fun g ↦
        zones.all fun z ↦ (piece m (lock g)).all fun a ↦ (neighbors a).all fun p ↦
          (contacts m g (read g p)).contains z || !(piece m z).any (near p)) = true := by
    decide +kernel
  intro a ha p hp b hb hn
  have hh := List.all_eq_true.mp h m (mem_modes m)
  have hg := List.all_eq_true.mp hh g (by cases g <;> decide)
  have hz := List.all_eq_true.mp hg z (mem_zones z)
  have he := List.all_eq_true.mp (List.all_eq_true.mp hz a ha) p hp
  have seen : (piece m z).any (near p) := List.any_eq_true.mpr ⟨b, hb, hn⟩
  simpa [seen] using he

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree.Patch
